module
public import Sharp.SplitHeat29WideEnvelope
public import Sharp.SplitHeat29FlameTriple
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

theorem wide_rate (hy : y ≤ 1/10) (hj : j ∈ Icc (0:ℝ) (1/3))
    (hv : v ∈ Icc (0:ℝ) (211/200))
    (hf : (1+j)*f^2 ≤ 1/(1-y)^2)
    (hI : I ≤ 2) :
    49*(f^2*2*v*(1+j)*I) ≤ 256 := by
  have hj₀ := hj.1
  have hv₀ := hv.1
  have hu : 9/10 ≤ 1-y := by linarith only [hy]
  have hu₀ : 0 < 1-y := by linarith only [hu]
  have hf' : (1+j)*f^2 ≤ 100/81 := hf.trans (by
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num) hu 2])
  linarith only [mul_le_mul_of_nonneg_left hI (show 0 ≤ f^2*v*(1+j) by positivity),
    mul_le_mul_of_nonneg_right hf' hv₀,hv.2]

theorem wide_triple (hy : y ∈ Icc (0:ℝ) (1/10)) (hw : 0 ≤ w) (hj : j ∈ Icc (0:ℝ) (1/3))
    (hv : v ∈ Icc (0:ℝ) (211/200))
    (hf : (1+j)*f^2 ≤ 1/(1-y)^2)
    (hI : I ≤ 2) (hK : K ≤ 40/(39*(1+j)))
    (ha : a^2 ≤ f^2*2*v*(1+j)*I*y^2*w)
    (hb : b^2 ≤ ((10/3)*j*v*((1-j)/5+Real.sqrt (1-j)/18)/(1-y)^3)*y*w^2)
    (hc : c^2 ≤ 3*v*(1+j)^3*K*y^2*w^3)
    (h : P ≤ a+b+c) :
    P ≤ wideEnvelope y w := by
  obtain ⟨_,h₂,h₃⟩ := factors (I:=0) hy.2 hj hv hf (by norm_num) hK
  have h₁ := wide_rate hy.2 hj hv hf hI
  have h₀ := hy.1
  refine wideEnvelope_parts h₀ hw h ?_ ?_ ?_
  · linarith only [ha,mul_le_mul_of_nonneg_right h₁ (show 0 ≤ y^2*w by positivity)]
  · linarith only [hb,mul_le_mul_of_nonneg_right h₂ (show 0 ≤ y*w^2 by positivity)]
  linarith only [hc,mul_le_mul_of_nonneg_right h₃ (show 0 ≤ y^2*w^3 by positivity)]

#print axioms wide_rate
#print axioms wide_triple

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
