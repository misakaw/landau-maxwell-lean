module

public import Landau.FrozenStep

@[expose] public section

/-! Summing the errors on a coarse interval. The endpoints may land between
two consecutive fine ticks, including when a whole block is skipped. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


structure Partition (π : ℕ → ℝ) (N : ℕ) (T r : ℝ) : Prop where
  start : π 0 = 0
  endpt : π N = T
  mono : Monotone π
  size : ∀ i < N, π (i+1) - π i ≤ r

variable {T r ε : ℝ} {π : ℕ → ℝ} {N : ℕ}

theorem Partition.inside (h : Partition π N T r) (hk : k ≤ N) : π k ∈ Icc 0 T :=
  ⟨h.start ▸ h.mono (Nat.zero_le k),h.endpt ▸ h.mono hk⟩

variable [NeZero d]

def block (M : Model d) (s t : ℝ) (v : Records d) :=
  (elapsed t v - elapsed s v) • M.sys.drift (M.value s v) +
    ∑ a, (driver a t v - driver a s v) • M.sys.noise a s (M.value s v)

theorem block_cylinder (M : Model d) (s t : ℝ) : Cylinder (block M s t) := by
  unfold block
  exact ((elapsed_cylinder t).sub (elapsed_cylinder s)).smul
    ((M.cylinder s).comp M.sys.drift_smooth.continuous) |>.plus
      (Cylinder.sum _ fun a _ => ((driver_cylinder a t).sub (driver_cylinder a s)).smul
        ((M.cylinder s).comp (M.sys.noise_smooth a s).continuous))

theorem block_read (M : Model d) (s t : ℝ) (n : ℕ) (w : Seed d) :
    block M s t (record n w) =
      frozen M.sys (mesh 1 n) M.start s (tick n s) (tick n t) w := by
  simp only [block,elapsed_read,driver_read,Model.read,Model.approx,frozen]

def sampledSum (M : Model d) (π : ℕ → ℝ) (N : ℕ) (v : Records d) :=
  M.start + ∑ i ∈ Finset.range N, block M (π i) (π (i+1)) v

theorem sum_cylinder (M : Model d) (π : ℕ → ℝ) (N : ℕ) : Cylinder (sampledSum M π N) :=
  (Cylinder.const _).plus (Cylinder.sum _ fun _ _ => block_cylinder _ _ _)

def recordedSum (M : Model d) (π : ℕ → ℝ) (k n : ℕ) (w : Seed d) :=
  sampledSum M π k (record n w)

@[simp] theorem recordedSum_zero (M : Model d) (π : ℕ → ℝ) (n : ℕ) :
    recordedSum M π 0 n = fun _ => M.start := by
  ext
  simp [recordedSum,sampledSum]

theorem recordedSum_succ (M : Model d) (π : ℕ → ℝ) (k n : ℕ) :
    recordedSum M π (k+1) n = recordedSum M π k n +
      frozen M.sys (mesh 1 n) M.start (π k) (tick n (π k)) (tick n (π (k+1))) := by
  funext w
  simp only [Pi.add_apply,recordedSum,sampledSum,Finset.sum_range_succ,← add_assoc,block_read]

theorem sum_past (M : Model d) (h : Monotone π) (k n : ℕ) :
    Past (tick n (π k)) (recordedSum M π k n) := by
  induction k with
  | zero => rw [recordedSum_zero]; exact fun _ _ _ => rfl
  | succ k ih =>
    rw [recordedSum_succ]
    have ht := tick_mono n (h k.le_succ)
    exact ((ih.mono ht).pair (frozen_past _ _ _ _ ht)).comp (fun p => p.1+p.2)

theorem System.Variation.block_step {M : Model d} (h : M.sys.Variation M.start T r ε)
    (hn : mesh 1 n ≤ r) (hp : Partition π N T r) (hk : k < N) :
    sampleError M.sys (mesh 1 n) M.start (tick n (π (k+1))) (recordedSum M π (k+1) n) + 3*ε ≤
      (1+mesh 1 n)^(tick n (π (k+1))-tick n (π k)) *
        (sampleError M.sys (mesh 1 n) M.start (tick n (π k)) (recordedSum M π k n) + 3*ε) := by
  let δ := mesh 1 n
  let i := tick n (π k)
  let j := tick n (π (k+1))
  let Y := recordedSum M π k n
  let A := fun l => sampleError M.sys δ M.start l
    (Y + frozen M.sys δ M.start (π k) i l) + 3*ε
  have hs := hp.inside hk.le
  have hu := hp.inside hk
  have hδ : 0 < δ := mesh_pos zero_lt_one n
  have h₀ : π k < i*δ+δ := grid_upper hδ (π k)
  have h₁ : j*δ ≤ π (k+1) := tick_lower n hu.1
  have h₂ := hp.size k hk
  have he : A j ≤ (1+δ)^(j-i)*A i := by
    apply geometric_steps (by positivity) (tick_mono n (hp.mono k.le_succ))
    intro l hil hlj
    have hl : i*δ ≤ l*δ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hil) hδ.le
    have hh : l*δ ≤ π (k+1) :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlj.le) hδ.le).trans h₁
    have hv : δ ≤ r := hn
    exact h.one_step hδ (mesh_one n) hs hil (hh.trans hu.2)
      (abs_le.mpr ⟨by linarith,by linarith⟩) (by linarith) (sum_past M hp.mono k n)
  rw [recordedSum_succ]
  unfold A at he
  rw [frozen_begin,add_zero] at he
  exact he

end
end Landau.Velocity.Walk
