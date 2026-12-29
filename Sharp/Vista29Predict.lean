module
public import Sharp.Vista29Rotation
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Vista
variable {d : ℕ}

open Dual.SplitHeat.Rectangle
variable {t y j R D A B L r : ℝ}

def factor (j : ℝ) := (1-j)/5+Real.sqrt (1-j)/18

/-- The two predictors are used for the same label. Here r is the
squared length of that label's transverse direction. -/
theorem scalar (hj : j ∈ Ioc (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1)
    (hR : R ∈ Icc (0:ℝ) 1) (hD : D ∈ Icc (0:ℝ) (j*(1-j)*y^2/(2*(1-y)^2)))
    (hr : 0 ≤ r) (hL : 0 ≤ L)
    (hg : A ≤ L*r*(1-R)+R*r^2*D) (hh : A ≤ L^2/(2*j)) :
    A ≤ L*r*(1-R)+L*r*y*Real.sqrt (1-j)/(2*(1-y)) := by
  have hj₀ := hj.1
  have hy₀ := hy.1
  have hu := sub_pos.mpr hy.2
  have hl : 0 ≤ L*r*(1-R) := mul_nonneg (mul_nonneg hL hr) (sub_nonneg.mpr hR.2)
  have hz : A-L*r*(1-R) ≤ r^2*D := by
    have hd := hD.1
    linarith only [hg,mul_le_mul_of_nonneg_right hR.2 (show 0 ≤ r^2*D by positivity)]
  apply sub_le_iff_le_add'.mp
  rcases le_total (A-L*r*(1-R)) 0 with hk|hk
  · exact hk.trans (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq (A-L*r*(1-R))]
  refine (mul_le_mul (hz.trans (mul_le_mul_of_nonneg_left hD.2 (sq_nonneg r)))
    ((sub_le_self _ hl).trans hh) hk (by have := sub_nonneg.mpr hj.2; positivity)).trans ?_
  rw [div_pow,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hj.2)]
  exact le_of_eq (by field_simp)

theorem orientation (hj : j ∈ Ioc (0:ℝ) 1) (ht : 0 < t)
    (hr : 0 ≤ r) (hL : 0 ≤ L)
    (hB : B ≤ r*(1-(rho j t)^2))
    (hg : A ≤ L*r*(1-(rho j t)^2)+(rho j t)^2*r^2*deviation j t)
    (hh : A ≤ L^2/(2*j)) :
    A/9+4*L/45*B ≤ L*r*scale t/(1-scale t)*factor j := by
  have hu := remaining t
  obtain ⟨hR,h₁,hD⟩ := interval_bounds (Ioc_subset_Icc_self hj) ht
  have h₂ := scalar hj ⟨(positive ht).le,(scale_range ht).2⟩ hR hD hr hL hg hh
  have h₃ := mul_le_mul_of_nonneg_left hB hL
  have h₄ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hL hr)
  unfold factor
  field_simp at h₂ h₄ ⊢
  linarith only [h₂,h₄,mul_le_mul_of_nonneg_right h₃ hu.le]

#print axioms scalar
#print axioms orientation

end Vista
end
end Landau.Sharp
