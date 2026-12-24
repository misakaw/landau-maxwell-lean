module

public import Landau.WalkMaxwell

@[expose] public section

/-! The linear weak solution with the Landau drift and prescribed temperature law. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000



variable {d : ℕ} {M : ℝ → Fin d → ℝ} {t : ℝ}
  {μ : Measure (Space d)} {H : ℝ}

theorem basis_r2 (i : Fin d) : r2 (e i) = 1 := by simp [r2,e,ite_pow]

theorem spinVec_bound (x : Space d) (i j : Fin d) : r2 (spinVec i j x) ≤ 4*r2 x := by
  have h := symmetric_cost (x i • e j) (x j • e i)
  rw [r2_smul,r2_smul,basis_r2,basis_r2] at h
  unfold spinVec
  linarith [r2_nonneg (x i • e j + x j • e i),coord_sq x i,coord_sq x j]

theorem maxwell_control (hd : 2 ≤ d) (hM : ∀ i, Continuous (fun t => M t i))
    (h : ∀ s, 0 ≤ s → Allowed (M s)) : (maxwellSystem M hM).Controlled := by
  intro T _
  have hc := count_nonneg d
  have hq := order_pos hd
  have hp : 0 ≤ count d / order d := by positivity
  refine ⟨max 4 (max (2*count d*d) (4*(count d/order d))),⟨by positivity,?_,?_⟩⟩
  · intro x
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (weight_pos x).le)
    change r2 ((-2:ℝ) • x) ≤ _
    rw [r2_smul,weight]
    linarith
  · rintro (i | ⟨i,j⟩) u hu x
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (weight_pos x).le)
      have h' := h u hu.1
      have hb : M u i ≤ d := (Finset.single_le_sum (f := M u)
        (fun k _ => h'.nonneg k) (Finset.mem_univ i)).trans_eq h'.trace
      change r2 (maxwellNoise M (.inl i) u x) ≤ _
      rw [maxwellNoise,r2_smul,basis_r2,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt
        (h'.nonneg _),mul_one]
      exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*count d)).trans
        (le_mul_of_one_le_right (by positivity) (weight_ge x))
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (weight_pos x).le)
      change r2 (maxwellNoise M (.inr (i,j)) u x) ≤ _
      rw [maxwellNoise,r2_smul,Real.sq_sqrt hp,weight]
      linarith only [mul_le_mul_of_nonneg_left (spinVec_bound x i j) hp,hp]

theorem maxwell_op (hd : 2 ≤ d) (hM : ∀ i, Continuous (fun t => M t i))
    (h : Allowed (M t)) {φ : Space d → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    (maxwellSystem M hM).op t φ = backward (M t) φ := by
  have : NeZero d := ⟨by omega⟩
  have hn := count_pos d
  funext x
  have hb : along φ x ((-2:ℝ) • x) = -2 * ∑ i, x i * D i φ x := by
    simp only [along,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  let V := fun a => maxwellNoise M a t x
  have hs : (∑ a, (∑ i, V a i * along (D i φ) x (V a)) / 2) =
      count d * (∑ i, ∑ j, (tensor x i j + if i = j then M t i else 0) * D i (D j φ) x) := by
    simp only [along,Finset.mul_sum,← mul_assoc,← Finset.sum_div]
    rw [Finset.sum_comm,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm,Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul,D_comm i j x hφ]
    unfold V
    rw [noise_covariance hd h]
    ring
  rw [backward_expansion _ _ hd hφ]
  simp only [System.op,action_zero,uniform_add,uniform_const]
  change along φ x ((-2:ℝ) • x) +
    (count d)⁻¹ * (∑ a, (∑ i, V a i * along (D i φ) x (V a)) / 2) = _
  rw [hs,inv_mul_cancel_left₀ hn.ne',hb]
  ring

def evolution (μ : Measure (Space d)) (H : ℝ) [NeZero d] [IsProbabilityMeasure μ] :=
  (maxwellSystem (prescribed μ) (prescribed_cont μ)).curve μ H

theorem evolution_zero [NeZero d] [IsProbabilityMeasure μ] (H : ℝ) : evolution μ H 0 = μ :=
  System.curve_zero _ _

theorem linear_solution [NeZero d] [IsProbabilityMeasure μ] (h : Standard μ)
    (hd : 2 ≤ d) (hh : 0 < H) : LinearLaw (prescribed μ) (evolution μ H) :=
  (maxwell_control hd (prescribed_cont μ) (fun _ ht => h.prescribed_allowed hd ht)).linearLaw
    h.toSecondMoments hh hd (fun _ ht _ hφ => maxwell_op hd _ (h.prescribed_allowed hd ht) hφ)

end
end Landau.Velocity.Walk
