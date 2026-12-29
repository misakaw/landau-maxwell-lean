module
public import Sharp.SplitHeat29FlameEnvelope
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Flame
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreFlame
open Band (mix Flat mix_sq mix_le wall wall_input elapsed ratio high major
  profile weightsAt scheme valid positive_weight match_weight vertex cold_info
  principal H0 H0_deriv width portion portion_eq tangent_sq)
variable {y w j P a b c v f I K : ℝ}

/-- Three independent scalar factors used to compare the signed integrals.
The hypotheses about the integrals themselves enter only in `triple`. -/
theorem factors (hy : y ≤ 1/10) (hj : j ∈ Icc (0:ℝ) (1/3))
    (hv : v ∈ Icc (0:ℝ) (211/200))
    (hf : (1+j)*f^2 ≤ 1/(1-y)^2)
    (hI : I ≤ 5/4) (hK : K ≤ 40/(39*(1+j))) :
    36*(f^2*2*v*(1+j)*I) ≤ 121 ∧
    25*((10/3)*j*v*((1-j)/5+Real.sqrt (1-j)/18)/(1-y)^3) ≤ 9 ∧
    4*(3*v*(1+j)^3*K) ≤ 25 := by
  have hj₀ := hj.1
  have hv₀ := hv.1
  have hu : 9/10 ≤ 1-y := by linarith only [hy]
  have hu₀ : 0 < 1-y := by linarith only [hu]
  have hf' : (1+j)*f^2 ≤ 100/81 := hf.trans (by
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num) hu 2])
  have hq : 0 ≤ 1-j := by linarith only [hj.2]
  have hl : Real.sqrt (1-j) ≤ 1 := Real.sqrt_le_one.mpr (by linarith only [hj₀])
  have hr : j*((1-j)/5+Real.sqrt (1-j)/18) ≤ 1/20+1/54 := by
    linarith only [mul_le_mul_of_nonneg_left hl hj₀,hj.2,sq_nonneg (j-1/2)]
  refine ⟨?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hI (show 0 ≤ f^2*v*(1+j) by positivity),
      mul_le_mul_of_nonneg_right hf' hv₀,hv.2]
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hr hv₀,hv.2,
      pow_le_pow_left₀ (by norm_num) hu 3]
  have hk : (1+j)*K ≤ 40/39 := by
    rw [le_div_iff₀ (by positivity)] at hK
    linarith only [hK]
  have hp : (1+j)^2 ≤ (4/3)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hj.2]) 2
  linarith only [mul_le_mul_of_nonneg_left hk (show 0 ≤ v*(1+j)^2 by positivity),
    mul_le_mul_of_nonneg_left hp hv₀,hv.2]

theorem triple (hy : y ∈ Icc (0:ℝ) (1/10)) (hw : 0 ≤ w) (hj : j ∈ Icc (0:ℝ) (1/3))
    (hv : v ∈ Icc (0:ℝ) (211/200))
    (hf : (1+j)*f^2 ≤ 1/(1-y)^2)
    (hI : I ≤ 5/4) (hK : K ≤ 40/(39*(1+j)))
    (ha : a^2 ≤ f^2*2*v*(1+j)*I*y^2*w)
    (hb : b^2 ≤ ((10/3)*j*v*((1-j)/5+Real.sqrt (1-j)/18)/(1-y)^3)*y*w^2)
    (hc : c^2 ≤ 3*v*(1+j)^3*K*y^2*w^3)
    (h : P ≤ a+b+c) :
    P ≤ envelope y w := by
  obtain ⟨h₁,h₂,h₃⟩ := factors hy.2 hj hv hf hI hK
  have h₀ := hy.1
  refine envelope_parts h₀ hw h ?_ ?_ ?_
  · linarith only [ha,mul_le_mul_of_nonneg_right h₁ (show 0 ≤ y^2*w by positivity)]
  · linarith only [hb,mul_le_mul_of_nonneg_right h₂ (show 0 ≤ y*w^2 by positivity)]
  linarith only [hc,mul_le_mul_of_nonneg_right h₃ (show 0 ≤ y^2*w^3 by positivity)]

#print axioms factors
#print axioms triple

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
