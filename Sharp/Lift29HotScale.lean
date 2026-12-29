module
public import Sharp.Lift29HotEquation
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat
namespace Hot
open Turn
variable {d n m : ℕ} {x z M p : Space d} {f g : Scalar d} {i j k : Fin d}
  {ν : Curve d} {μ : Measure (Space d)} {t s a b T r P l c v u : ℝ}

variable {W : ℝ → Form d} {M' z' : ℝ → Space d} {θ B : ℝ → ℝ}

theorem twist_scale (k : Fin d) (z : Space d) (f : Scalar d) (x : Space d) (θ : ℝ) :
    twist k (θ • z) f x = θ * twist k z f x := by
  simp only [twist,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem Equation.scale (h : Equation W M' ν k z' 0 T)
    (hθ : ContinuousOn θ (Icc 0 T))
    (h' : ∀ t ∈ Ioc 0 T, HasDerivAt θ (B t*θ t) t) :
    Equation (fun t => θ t • W t) M' ν k (fun t => θ t • z' t) B T := by
  refine ⟨by rw [h.start,smul_zero],?_,?_⟩
  · intro n f hf
    exact hθ.mul (h.cont hf)
  intro t ht
  obtain ⟨V,hv,hu⟩ := h.evolution t ht
  refine ⟨(B t*θ t) • W t + θ t • V,?_,?_⟩
  · intro n f hf
    exact (h' t ht).mul (hv hf)
  intro n f hf
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hu hf,Pi.zero_apply,
    zero_mul,add_zero,twist_scale,integral_const_mul]
  ring

theorem scaled_capacity {V : Form d} {u : ℝ} (h : Capacity μ V u)
    (ha : 0 < a) : Capacity μ (a • V) (a^2*u) := by
  intro n f hf l hl
  have hh := mul_nonneg ha.le (h hf (l*a) (mul_pos hl ha))
  rw [LinearMap.smul_apply,smul_eq_mul]
  rw [mul_add,mul_add,← mul_assoc a (1/(l*a)),
    show a*(1/(l*a)) = 1/l by field_simp] at hh
  linarith only [hh]

#print axioms Equation.scale
#print axioms scaled_capacity

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
