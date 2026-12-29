module
public import Sharp.Lift29HotCenter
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

variable {M' : ℝ → Space d} {W V : ℝ → Form d} {F : ℝ → Scalar d}

theorem arm_average (hm : ∀ i, firstMoment μ i = u*x i) (k : Fin d) :
    (∑ i, arm k x i * (∫ v, v i ∂μ)) = u*(r2 (Shift.off k x)/2) := by
  rw [← arm_dot,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change arm k x i * firstMoment μ i = _
  rw [hm]
  ring

theorem arm_twist (h : ∀ i, Integrable (fun v : Space d => v i) μ)
    (hm : ∀ i, firstMoment μ i = u*x i) (k : Fin d) :
    2/order d*(∫ v, twist k (arm k x) (fun y => y k) v ∂μ) = u*transverse k x := by
  simp only [twist_coordinate]
  rw [integral_finsetSum _ (fun i _ => (h i).const_mul (arm k x i))]
  simp only [integral_const_mul]
  rw [arm_average hm k,transverse]
  ring

theorem arm_toll [IsProbabilityMeasure μ] (h : ∀ i, Integrable (fun v : Space d => v i) μ)
    (hm : ∀ i, firstMoment μ i = u*x i) (k : Fin d) (c r a : ℝ) :
    2/order d*(∫ v, toll c r (a • arm k x) v ∂μ) =
      ((c-4*r)*a*u+a^2/2)*transverse k x := by
  have hi (i) : Integrable (fun v : Space d =>
      (c-4*r)*(a • arm k x) i*v i+((a • arm k x) i)^2) μ :=
    ((h i).const_mul _).add (integrable_const _)
  unfold toll
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have he (i : Fin d) :
      (∫ v, (c-4*r)*(a • arm k x) i*v i+((a • arm k x) i)^2 ∂μ) =
      (c-4*r)*a*(arm k x i*(∫ v, v i ∂μ)) + a^2*(arm k x i)^2 := by
    rw [integral_add ((h i).const_mul _) (integrable_const _),integral_const_mul,
      integral_const,probReal_univ,one_smul,Pi.smul_apply,smul_eq_mul]
    ring
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [arm_average hm k,arm_norm,transverse]
  ring

#print axioms arm_twist
#print axioms arm_toll

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
