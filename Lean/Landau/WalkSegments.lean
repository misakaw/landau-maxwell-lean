module

public import Landau.WalkLimit

@[expose] public section

/-! Telescoping on arbitrary short segments of a vanishing mesh.
The real-time limit is differentiated only at positive times. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000


variable {δ s t L a b r m H : ℝ} {i j : ℕ} {f : ℕ → ℝ}

theorem chain_inequality (h : ∀ k, i ≤ k → k < j → |f (k+1)-f k| ≤ L)
    (hij : i ≤ j) : |f j - f i| ≤ ((j:ℝ) - i)*L := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hs := (abs_sub_le (f (j+1)) (f j) (f i)).trans (add_le_add
      (h j hij j.lt_succ_self) (ih (fun k hk hl => h k hk (by omega))))
    push_cast
    linarith

theorem grid_inequality (hδ : 0 < δ)
    (hi : i*δ ∈ Icc a b) (hj : j*δ ∈ Icc a b)
    (h : ∀ k : ℕ, k*δ ∈ Icc a b → |f (k+1) - f k| ≤ δ*L) :
    |f j - f i| ≤ L * |j*δ - i*δ| := by
  have ordered (k l : ℕ) (hk : k*δ ∈ Icc a b) (hl : l*δ ∈ Icc a b) (ho : k ≤ l) :
      |f l - f k| ≤ L * |l*δ - k*δ| := by
    have hsub (p : ℕ) (hp : k ≤ p) (hp' : p < l) : p*δ ∈ Icc a b :=
      ⟨hk.1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) hδ.le),
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp'.le) hδ.le).trans hl.2⟩
    refine (chain_inequality (fun p h₁ h₂ => h p (hsub p h₁ h₂)) ho).trans_eq ?_
    rw [abs_of_nonneg (sub_nonneg.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ho) hδ.le))]
    ring
  rcases le_total i j with hij|hij
  · exact ordered i j hi hj hij
  · rw [abs_sub_comm (f j),abs_sub_comm ((j:ℝ)*δ)]
    exact ordered j i hj hi hij

theorem slope_segment (hδ : 0 < δ) (hi : i*δ ∈ Icc a b) (hj : j*δ ∈ Icc a b)
    (h : ∀ k : ℕ, k*δ ∈ Icc a b → |f (k+1) - f k - δ*m| ≤ δ*L) :
    |f j - f i - (j*δ-i*δ)*m| ≤ L * |j*δ - i*δ| := by
  let g (k : ℕ) := f k - k*δ*m
  have he (k : ℕ) : g (k+1) - g k = f (k+1) - f k - δ*m := by
    unfold g
    push_cast
    ring
  rw [show f j - f i - (j*δ-i*δ)*m = g j - g i by unfold g; ring]
  exact grid_inequality hδ hi hj (fun k hk => by rw [he]; exact h k hk)

def ConsistentAt (H : ℝ) (F : ℕ → ℕ → ℝ) (t m : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ᶠ n in refineNat,
    ∀ k : ℕ, |k * mesh H n - t| ≤ r →
      |F n (k+1) - F n k - mesh H n * m| ≤ mesh H n * ε

theorem ConsistentAt.derivative {F : ℕ → ℕ → ℝ} {g : ℝ → ℝ}
    (h : ConsistentAt H F t m) (hh : 0 < H) (ht : 0 < t)
    (hlim : ∀ s : ℝ, 0 ≤ s → Tendsto (fun n => F n (grid (mesh H n) s)) refineNat (𝓝 (g s))) :
    HasDerivAt g m t := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨R,hR,hstep⟩ := h ε he
  filter_upwards [Ioi_mem_nhds ht,Metric.ball_mem_nhds t hR] with s hs hs'
  have hs₀ := le_of_lt (show 0 < s from hs)
  have hd : |s-t| < R := by rwa [Metric.mem_ball,Real.dist_eq] at hs'
  have hgrid (u : ℝ) (hu : 0 ≤ u) (he' : |u-t| < R) :
      ∀ᶠ n in refineNat, grid (mesh H n) u * mesh H n ∈ Icc (t-R) (t+R) := by
    have h₀ := abs_lt.mp he'
    exact (grid_limit hh hu).eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hv := (grid_limit hh hs₀).sub (grid_limit hh ht.le)
  have hw := (((hlim s hs₀).sub (hlim t ht.le)).sub (hv.mul_const m)).abs
  simp only [Real.norm_eq_abs,smul_eq_mul]
  refine le_of_tendsto_of_tendsto hw (hv.abs.const_mul ε) ?_
  filter_upwards [hgrid s hs₀ hd,hgrid t ht.le (by simpa using hR),hstep] with n hi hj hk
  exact slope_segment (mesh_pos hh n) hj hi (fun k h' => hk k
    (abs_le.mpr ⟨by linarith [h'.1],by linarith [h'.2]⟩))

end
end Landau.Velocity.Walk
