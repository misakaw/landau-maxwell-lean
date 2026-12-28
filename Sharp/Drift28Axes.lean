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

namespace Delta.Axes

open Two

def taxH (q M N K G O W x c h v : ℝ) :=
  (c*M+x*N+(v+2*h))^2/(2*M) + (1/q)*c^2/2*K +
    2*x*c*((1/q)*G-O*W) - 2*h*c

def hotH (q R x c B A Y h v : ℝ) :=
  -4*block (1+q*R-B) B x A + 2*block (1-R) 0 x Y +
  taxH q (1-R) (2*speed q R) (q*(1-R)) (q*speed q R) 2 (-(q*speed q R)) x c h v -
    (basalRate x c (2*B-q*speed q R) (4*Axial.n q*(q*speed q R)-8*B) B A + 2*A*v)

def coldH (q R x c B A Y h v : ℝ) :=
  -2*Axial.n q*block (1-R) 0 x Y + 2*block (1+q*R-B) B x A/q +
  taxH q (1+R/q) (-2*speed q R/q) (1+q*R) (-(q*speed q R)) (Axial.n q) (speed q R)
    x c h v - (basalRate x c (speed q R) (-4*Axial.n q*speed q R) 0 Y + 2*Y*v)

def F (R c A Y v : ℝ) :=
  2*(1-R)*((c/2+Y-A)^2 + (c/2+Y-A+v/(2*(1-R)))^2)

def G (q R x c B A Y Z h v : ℝ) :=
  2/q*((1+q*R-B)*(c/2+A-Y)^2 + B*(c/2-2*x-Y)^2 +
    (q+R)*(c/2-Y-Z+q*(v+2*h)/(2*(q+R)))^2)

variable {q R x c B A Y Z v : ℝ}

/-- An added scalar heat demand changes only one of the two original
squares. The angular square keeps its original target. -/
theorem hot (hq : 0 < q) (hR : 0 < 1-R)
    (ha : (1+q*R-B)*A = x*(2*B-q*speed q R)+h) (hy : Y*(1-R) = x*speed q R+h) :
    hotH q R x c B A Y h v = F R c A Y v := by
  have he : (c*(1-R)+x*(2*speed q R)+(v+2*h))^2/(2*(1-R)) =
      2*(1-R)*(c/2+Y+v/(2*(1-R)))^2 := by
    rw [show x*(2*speed q R) = 2*(Y*(1-R)-h) by rw [hy];ring]
    field_simp
    ring
  unfold hotH taxH F
  rw [he]
  unfold block basalRate speed Axial.n
  unfold speed Axial.n at ha hy
  linear_combination (norm := (field_simp;ring)) (-8*A+4*c)*ha + (8*A-2*c)*hy

theorem cold (hq : 0 < q) (hM : 0 < q+R)
    (ha : (1+q*R-B)*A = x*(2*B-q*speed q R)+h) (hy : Y*(1-R) = x*speed q R+h)
    (hz : Z*(q+R) = x*speed q R) :
    coldH q R x c B A Y h v = G q R x c B A Y Z h v := by
  have hm : 0 < 1+R/q := by rw [← div_self hq.ne',← add_div];exact div_pos hM hq
  have he : (c*(1+R/q)+x*(-2*speed q R/q)+(v+2*h))^2/(2*(1+R/q)) =
      2*(1+R/q)*(c/2-Z+q*(v+2*h)/(2*(q+R)))^2 := by
    rw [show x*(-2*speed q R/q) = -2*(Z*(q+R))/q by rw [hz];ring]
    field_simp
    ring
  unfold coldH taxH G
  rw [he]
  unfold block basalRate speed Axial.n
  unfold speed Axial.n at ha hy hz
  linear_combination (norm := (field_simp;ring))
    ((4*Y-2*c)/q)*ha + ((-4*Y+2*c)*(1+q)/q)*hy - (4*Y/q)*hz

#print axioms hot
#print axioms cold

end Delta.Axes

end Dual

end
end Landau.Sharp
