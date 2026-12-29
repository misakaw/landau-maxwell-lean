module
public import Sharp.Turn29CenterMass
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

namespace Turn

namespace Center
open Landau.Sharp.Dual.Turn.Frame
variable {d n : ℕ} {x z M p : Space d} {f : Scalar d} {i j k : Fin d}
  {ν : Curve d} {t s a b T r P : ℝ}

/-- The coefficient of the transverse second moment has the factor
exp(-4t). All remaining terms carry 1/(d−1) or 1/d. -/
def rent (d : ℕ) (δ l P c t : ℝ) :=
  c^2/2*(order d-1)*δ*(Real.exp (-2*t)^2*l + P*t*(8/order d+4*δ/(d:ℝ)))

theorem tax_eq {l : ℝ} (hp : ∀ i, i ≠ k → p i = l) (z : Space d)
    (P c B t : ℝ) :
    tax k p z P c B t =
      ((1/order d)*(c/2)^2*(Real.exp (-2*t)^2*(2*l*(order d-1))+
        P*t*4*(1/order d)*(4*(order d-1))))*transverse k z +
      (1/order d)*(c/2)^2*P*t*B := by
  rw [tax,label_eq hp,angular]
  ring

variable {ι : Type*} [Fintype ι] {A : Cloud ι d}

theorem pool_tax (hd : 2 ≤ d) (hs : Standard A.start)
    {l : ℝ} (hp : ∀ i, i ≠ k → p i = l) (P c t : ℝ) :
    (∑ a, A.p a * tax k p (A.z a) P c (spread d (diffusivity A.start k)) t) =
      rent d (diffusivity A.start k) l P c t := by
  have hq := order_pos hd
  simp only [tax_eq hp,mul_add (A.p _),Finset.sum_add_distrib]
  rw [← Finset.sum_mul,A.total,one_mul]
  conv_lhs =>
    lhs
    enter [2,i]
    rw [mul_left_comm]
  rw [← Finset.mul_sum,cloud_sum hd A hs,rent,spread]
  field_simp
  ring

#print axioms pool_tax

end Center
end Turn
end Dual
end
end Landau.Sharp
