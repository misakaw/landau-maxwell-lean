module
public import Sharp.Beam28Algebra
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

namespace Two

def massB (q x : ℝ) := (q+1)*Axial.u x^2

theorem an_eq {q R x : ℝ} (h : 0 < q) : Axial.an q R x = x*(2*massB q x-q*speed q R) := by
  unfold Axial.an massB speed Axial.n
  field_simp

theorem dn_eq (q R x : ℝ) : Axial.dn q R x = x*speed q R := by
  unfold Axial.dn speed
  ring

variable {q R x : ℝ}

theorem A_eq (hq : 0 < q) (hv : 0 < Axial.cap q R x) :
    (1+q*R-massB q x)*Axial.A q R x = x*(2*massB q x-q*speed q R) := by
  rw [← an_eq hq]
  change Axial.cap q R x * (Axial.an q R x / Axial.cap q R x) = _
  field_simp

theorem D_eq (hR : 0 < 1-R) (q x : ℝ) :
    Axial.D q R x * (1-R) = x*speed q R := by
  rw [← dn_eq, Axial.D,div_mul_cancel₀ _ hR.ne']

theorem hot_eq (hq : 0 < q) (hR : 0 < 1-R) (hv : 0 < Axial.cap q R x) :
    hot q R x (Axial.r x) (massB q x) (Axial.A q R x) (Axial.D q R x) =
      Axial.F q R x :=
  hot_identity hq hR (A_eq hq hv) (D_eq hR q x)

theorem cold_eq (hq : 0 < q) (hR : 0 < 1-R) (hM : 0 < q+R) (hv : 0 < Axial.cap q R x) :
    cold q R x (Axial.r x) (massB q x) (Axial.A q R x) (Axial.D q R x) =
      Axial.G q R x := by
  refine cold_identity (Z:=Axial.dn q R x/(q+R)) hq hM (A_eq hq hv) (D_eq hR q x) ?_
  exact (div_mul_cancel₀ _ hM.ne').trans (dn_eq _ _ _)

#print axioms hot_eq
#print axioms cold_eq

end Two

end Dual

end
end Landau.Sharp
