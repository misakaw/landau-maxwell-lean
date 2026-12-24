module

public import Landau.CoarseInterval

@[expose] public section

/-! Arbitrary left-endpoint partitions and an L² estimate obtained
before passage to the joint finite-dimensional limit. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable [NeZero d] {M : Model d} {T r ε : ℝ} {π : ℕ → ℝ} {N : ℕ}

def coarseCost (M : Model d) (π : ℕ → ℝ) (k n : ℕ) :=
  sampleError M.sys (mesh 1 n) M.start (tick n (π k)) (recordedSum M π k n)

theorem coarse_begin (M : Model d) (hp : π 0 = 0) (n : ℕ) : coarseCost M π 0 n = 0 := by
  simp [coarseCost,hp,sampleError,System.sample,iterateSeed,r2]

theorem System.Variation.partition_step (h : M.sys.Variation M.start T r ε)
    (hn : mesh 1 n ≤ r) (hp : Partition π N T r) (hk : k ≤ N) :
    coarseCost M π k n + 3*ε ≤ (1+mesh 1 n)^tick n (π k) * (3*ε) := by
  induction k with
  | zero => simp [coarse_begin M hp.start,hp.start]
  | succ k ih =>
    have ht := tick_mono n (hp.mono k.le_succ)
    have hv := mesh_pos (show (0:ℝ) < 1 from zero_lt_one) n
    refine (h.block_step hn hp hk).trans ?_
    refine (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk))
      (pow_nonneg (by positivity) _)).trans_eq ?_
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel ht]

theorem System.Variation.partition (h : M.sys.Variation M.start T r ε) (he : 0 ≤ ε)
    (hn : mesh 1 n ≤ r) (hp : Partition π N T r) :
    coarseCost M π N n ≤ Real.exp T * (3*ε) := by
  have hb := h.partition_step hn hp (le_refl N)
  have ht := (hp.inside (le_refl N)).1
  rw [hp.endpt] at hb ht
  have hu := growth_pow zero_le_one (mesh_pos zero_lt_one n).le (tick_lower n ht)
  simp only [one_mul] at hu
  exact (le_add_of_nonneg_right (by positivity)).trans
    (hb.trans (mul_le_mul_of_nonneg_right hu (by positivity)))

def stepIntegral (S : System d) (V : ℝ → Space d) (B : Channel d → ℝ → ℝ) (s t : ℝ) :=
  (t-s) • S.drift (V s) + ∑ a, (B a t - B a s) • S.noise a s (V s)

def leftSum (M : Model d) (π : ℕ → ℝ) (N : ℕ) (v : Records d) :=
  M.start + ∑ i ∈ Finset.range N, stepIntegral M.sys (fun s => M.value s v)
    (fun a t => driver a t v) (π i) (π (i+1))

namespace Experiment
variable (E : Experiment d)

theorem clock_eq (hp : Partition π N T r) (M : Model d) :
    ∀ᵐ w ∂E.P, sampledSum M π N (E.obs w) = leftSum M π N (E.obs w) := by
  have hi : ∀ᵐ w ∂E.P, ∀ i : ℕ, i ≤ N → elapsed (π i) (E.obs w) = π i := by
    apply ae_all_iff.mpr
    intro i
    by_cases hv : i ≤ N
    · exact (E.elapsed_ae (hp.inside hv).1).mono fun _ he _ => he
    · exact ae_of_all _ fun _ h => (hv h).elim
  filter_upwards [hi] with w hw
  unfold sampledSum leftSum
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have ht := Finset.mem_range.mp hi
  rw [block,hw _ ht.le,hw _ ht]
  rfl

theorem mse_bound (h : M.sys.Variation M.start T r ε) (he : 0 ≤ ε) (hr : 0 < r)
    (hp : Partition π N T r) :
    Integrable (fun w => r2 (E.path M T w - leftSum M π N (E.obs w))) E.P ∧
      (∫ w, r2 (E.path M T w - leftSum M π N (E.obs w)) ∂E.P) ≤ Real.exp T*(3*ε) := by
  let F (v : Records d) := r2 (M.value T v - sampledSum M π N v)
  have hf : Cylinder F :=
    ((M.cylinder T).sub (sum_cylinder M π N)).comp (T := r2) smooth_r2.continuous
  have hh := E.bound_const (C := Real.exp T*(3*ε)) hf (fun _ => r2_nonneg _) (by
    filter_upwards [(mesh_limit 1).eventually_le_const hr] with n hn
    have h₁ : Past (tick n T) (recordedSum M π N n) := hp.endpt ▸ sum_past M hp.mono N n
    have h₂ := (M.past n T).pair h₁
    refine ⟨(h₂.comp (fun p => r2 (p.1-p.2))).int,?_⟩
    have hb := h.partition he hn hp
    rw [coarseCost,hp.endpt] at hb
    exact hb)
  have hx : (fun w => F (E.obs w)) =ᵐ[E.P]
      (fun w => r2 (E.path M T w - leftSum M π N (E.obs w))) := by
    filter_upwards [E.clock_eq hp M] with w hw
    unfold F
    rw [hw]
    rfl
  exact ⟨hh.1.congr hx,(integral_congr_ae hx).symm.trans_le hh.2⟩

theorem left_converges (ha : M.sys.Affine) (hT : 0 ≤ T) {b : ℝ} (hb : 0 < b) :
    ∃ r > 0, ∀ (π : ℕ → ℝ) (N : ℕ), Partition π N T r →
      Integrable (fun w => r2 (E.path M T w - leftSum M π N (E.obs w))) E.P ∧
      (∫ w, r2 (E.path M T w - leftSum M π N (E.obs w)) ∂E.P) < b := by
  let ε := b/6/Real.exp T
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨r,hr,h⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (ha.variation_limit M.start hT he)).exists
  refine ⟨r,hr,fun π N hp => ?_⟩
  have hu := E.mse_bound h he.le hr hp
  have hc : Real.exp T * (3*ε) = b/2 := by unfold ε; field_simp; ring
  exact ⟨hu.1,hu.2.trans_lt (hc.trans_lt (half_lt_self hb))⟩

end Experiment

end
end Landau.Velocity.Walk
