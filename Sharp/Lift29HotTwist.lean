module
public import Sharp.Lift29HotSum
public import Sharp.Lift29HotKick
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

/-- Perturbation in the rotational driver and its compensating
linear forcing. Here z already includes its time-dependent multiplier. -/
def twist (k : Fin d) (z : Space d) (g : Scalar d) (x : Space d) :=
  ∑ i, z i * rot i k g x

def forcing (k : Fin d) (p z : Space d) : Space d :=
  fun i => (2/order d)*p k*z i

def toll (c u : ℝ) (z x : Space d) :=
  ∑ i, ((c-4*u)*z i*x i+(z i)^2)

theorem twist_poly (k : Fin d) (z : Space d) (hf : Poly n f) :
    Poly n (twist k z f) :=
  Poly.sum (F:=fun i x => z i * rot i k f x) _ fun i _ => (hf.spin i k).smul _

theorem toll_poly (c u : ℝ) (z : Space d) : Poly 1 (toll c u z) :=
  Poly.sum (F:=fun i x => (c-4*u)*z i*x i+(z i)^2) _ fun i _ =>
    ((Poly.variable i).smul _).add (Poly.const _ _)

theorem balance_point (hz : z k = 0) (p : Space d) (f : Scalar d) (x : Space d) (c u : ℝ) :
    kick p (forcing k p z) u f x + (2/order d)*p k*toll c u z x =
      (2/order d)*extraBox k p c z f x + (4/order d)*twist k z (D k f) x := by
  have hle : extraBox k p c z f x = ∑ i, added k i p c (z i) f x := by
    rw [extraBox,← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ k)]
    simp [added,hz]
  rw [hle,kick,toll,twist]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold added current forcing
  ring

theorem balance_charge (ht : Tails μ) (hz : z k = 0) (p : Space d) (hf : Poly n f)
    (c u : ℝ) :
    (∫ x, kick p (forcing k p z) u f x ∂μ) +
        (2/order d)*p k*(∫ x, toll c u z x ∂μ) =
      (2/order d)*(∫ x, extraBox k p c z f x ∂μ) +
        (4/order d)*(∫ x, twist k z (D k f) x ∂μ) := by
  have h₁ := ht.poly (kick_poly p (forcing k p z) u hf)
  have h₂ := ht.poly (toll_poly c u z)
  have h₃ := ht.poly (extra_poly k p c z hf)
  have h₄ := ht.poly (twist_poly k z (hf.dx k))
  rw [← integral_const_mul (2/order d*p k),← integral_const_mul (2/order d),
    ← integral_const_mul (4/order d),← integral_add h₁ (h₂.const_mul _),
    ← integral_add (h₃.const_mul _) (h₄.const_mul _)]
  exact integral_congr_ae (ae_of_all _ fun x => balance_point hz p f x c u)

#print axioms balance_charge

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
