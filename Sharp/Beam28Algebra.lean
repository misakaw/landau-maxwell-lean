module
public import Sharp.Reserve28Rate
public import Sharp.AxialForcing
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

def speed (q R : ℝ) := 2*Axial.n q*R
def block (V B x z : ℝ) := z^2 * V + 4*x^2*B
def tax (q M N K G O W x c : ℝ) :=
  (c*M+x*N)^2/(2*M) + (1/q)*c^2/2*K + 2*x*c*((1/q)*G-O*W)

def hot (q R x c B A Y : ℝ) :=
  -4*block (1+q*R-B) B x A + 2*block (1-R) 0 x Y +
  tax q (1-R) (2*speed q R) (q*(1-R)) (q*speed q R) 2 (-(q*speed q R)) x c -
    basalRate x c (2*B-q*speed q R) (4*Axial.n q*(q*speed q R)-8*B) B A

def cold (q R x c B A Y : ℝ) :=
  -2*Axial.n q*block (1-R) 0 x Y + 2*block (1+q*R-B) B x A/q +
  tax q (1+R/q) (-2*speed q R/q) (1+q*R) (-(q*speed q R)) (Axial.n q) (speed q R) x c -
    basalRate x c (speed q R) (-4*Axial.n q*speed q R) 0 Y

variable {q R x c B A Y Z : ℝ}

theorem hot_identity (hq : 0 < q) (hR : 0 < 1-R)
    (ha : (1+q*R-B)*A = x*(2*B-q*speed q R)) (hy : Y*(1-R) = x*speed q R) :
    hot q R x c B A Y = 4*(1-R)*(c/2+Y-A)^2 := by
  have he : (c*(1-R)+x*(2*speed q R))^2/(2*(1-R)) = 2*(1-R)*(c/2+Y)^2 := by
    rw [show x*(2*speed q R) = 2*(Y*(1-R)) by rw [hy];ring]
    field_simp
  unfold hot tax
  rw [he]
  unfold block basalRate speed Axial.n
  unfold speed Axial.n at ha hy
  linear_combination (norm := (field_simp;ring)) (-8*A+4*c)*ha + (8*A-2*c)*hy

theorem cold_identity (hq : 0 < q) (hM : 0 < q+R)
    (ha : (1+q*R-B)*A = x*(2*B-q*speed q R)) (hy : Y*(1-R) = x*speed q R)
    (hz : Z*(q+R) = x*speed q R) :
    cold q R x c B A Y =
    2/q*((1+q*R-B)*(c/2+A-Y)^2+B*(c/2-2*x-Y)^2+(q+R)*(c/2-Y-Z)^2) := by
  have hm : 0 < 1+R/q := by rw [← div_self hq.ne',← add_div]; exact div_pos hM hq
  have he : (c*(1+R/q)+x*(-2*speed q R/q))^2/(2*(1+R/q)) =
      2*(1+R/q)*(c/2-Z)^2 := by
    rw [show x*(-2*speed q R/q) = -2*(Z*(q+R))/q by rw [hz];ring]
    field_simp
    ring
  unfold cold tax
  rw [he]
  unfold block basalRate speed Axial.n
  unfold speed Axial.n at ha hy hz
  linear_combination (norm := (field_simp;ring))
    ((4*Y-2*c)/q)*ha + ((-4*Y+2*c)*(1+q)/q)*hy - (4*Y/q)*hz

#print axioms hot_identity
#print axioms cold_identity

end Two

end Dual

end
end Landau.Sharp
