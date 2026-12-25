module
public import Sharp.ActiveAxis
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

variable {δ A B : ℝ}


theorem cold_cost (hd : 2 ≤ d) {T I : Fin d → ℝ} (hT : ∀ i, 0 ≤ T i)
    (htr : ∑ i, T i = (d:ℝ)) (hl : order d ≤ ∑ i, (1 - T i/(d:ℝ))*I i)
    {K : ℝ} (hk : 0 ≤ K) (hc : ∀ i, K*I i ≤ B) :
    (∑ i, (3*T i-5/2)*(K*I i)) ≤
      (3*(d:ℝ)-5/2)*B - (5/2)*K*order d := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  have hpos : 0 ≤ 3-5/(2*(d:ℝ)) := by field_simp; linarith
  have hi : ∑ i, T i * (K*I i) ≤ (d:ℝ)*B := by
    refine (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hc i) (hT i)).trans ?_
    rw [← Finset.sum_mul,htr]
  have he : (∑ i, (3*T i-5/2)*(K*I i)) =
      (3-5/(2*(d:ℝ))) * ∑ i, T i*(K*I i) -
        (5/2)*K*(∑ i, (1-T i/(d:ℝ))*I i) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  refine sub_le_sub ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
  exact (mul_le_mul_of_nonneg_left hi hpos).trans_eq (by field_simp)

theorem drop_scalar {D q s y V : ℝ} (hd : 2 ≤ D) (hq : q = D-1)
    (hs : s ≤ 1)
    (h : ∀ B : ℝ, min 1 y ≤ B →
      q * V ≤ (3*D-5/2)*B - (5/2)*(y*s)*q) (hs₀ : 0 ≤ s) :
    V ≤ 3+1/(2*q)-5/2*s := by
  have hp : 0 < q := by linarith
  apply le_of_mul_le_mul_left _ hp
  have he : q*(3+1/(2*q)-5/2*s) = 3*D-5/2-5/2*s*q := by field_simp;linarith
  rw [he]
  rcases le_total 1 y with hh|hh
  · have hw := h 1 (min_le_left _ _)
    linarith only [hw,mul_nonneg (mul_nonneg (sub_nonneg.mpr hh) hs₀) hp.le]
  have hw := h y (min_le_right _ _)
  have hnon : 0 ≤ 3*D-5/2-5/2*s*q := by
    linarith only [hq,hd,mul_le_mul_of_nonneg_right hs hp.le]
  linarith only [hw,mul_le_of_le_one_left hnon hh]

#print axioms cold_cost
#print axioms drop_scalar

end
end Landau.Sharp
