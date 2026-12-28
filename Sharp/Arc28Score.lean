module
public import Sharp.Arc28Precision
public import Sharp.Arc28Quadratic
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open TiltMixed PlaneHeat

def j₁ (q : ℝ) := 1-loss q/2
def j₂ (q : ℝ) := 1/2-3*loss q/4

def f₁ (q : ℝ) (w : State) := loss q*(w .dzr+omega q)-omega q*j₁ q*(w .zr-q^2)
def f₂ (q : ℝ) (w : State) := loss q*w .dzi-omega q*j₂ q*w .zi
def g₁ (q : ℝ) (w : State) := -loss q*w .dzi+omega q*(j₁ q-1/2)*w .zi
def g₂ (q : ℝ) (w : State) := loss q*(w .dzr+omega q)-omega q*(j₂ q-1/2)*(w .zr-q^2)

def covVel (q y : ℝ) (w : State) : Sym :=
  let x := loss q
  let z := omega q
  let r := amp x y
  let P := covariance q y w
  ⟨x*(z*(1+y*w .lr)-r*w .dlr)-2*z*j₁ q*P.a,
    x*(z*y*w .li-r*w .dli)-z*(j₁ q+j₂ q)*P.b,
    x*(z*(1-y*w .lr)+r*w .dlr)-2*z*j₂ q*P.c⟩

def timeNum (q y : ℝ) (w : State) :=
  let P := covariance q y w
  lowerDet q y*(2*P.adj.form (f₁ q w) (f₂ q w)+y*loss q*P.adj.form (g₁ q w) (g₂ q w))+
    P.variation (covVel q y w)

def timeDen (q y : ℝ) := (lowerDet q y)^2*(loss q)^2*(omega q)^2
def timeBound (q y : ℝ) (w : State) := timeNum q y w / timeDen q y
def leftVar (q y : ℝ) (w : State) := (covariance q y w).left (loss q)

/-- Components of the transverse velocity, the two corrected velocities,
the conditional precisions and the quadratic parameter-score coefficients. -/
def data (q y : ℝ) (w : State) : Angular :=
  let P := covariance q y w
  let x := loss q
  let z := Real.sqrt x
  let d := x*omega q
  ⟨g₁ q w/(d*z),g₂ q w/d,-w .zi/z,(w .zr-q^2)/x,
    P.ph x,P.pc x,P.upper x,
    P.adj.form (f₁ q w) (f₂ q w)/(P.det*d^2),
    2*z*P.adj.pair (f₁ q w) (f₂ q w) (g₁ q w) (g₂ q w)/(P.det*d^2),
    x*P.adj.form (g₁ q w) (g₂ q w)/(P.det*d^2),
    P.variation (covVel q y w)/(P.det^2*d^2)⟩

theorem score_le {f g r D E d x y : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (hr : 0 ≤ r)
    (hE : 0 < E) (hD : E ≤ D) (hd : 0 < d) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2*(f/(D*d^2))+y*(x*g/(D*d^2))+r/(D^2*d^2) ≤
    (E*(2*f+y*x*g)+r)/(E^2*d^2) := by
  calc
    _ = (2*f+y*x*g)/(D*d^2)+r/(D^2*d^2) := by ring
    _ ≤ (2*f+y*x*g)/(E*d^2)+r/(E^2*d^2) := by
      exact add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hD (sq_nonneg _)))
        (div_le_div_of_nonneg_left hr (by positivity)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hE.le hD 2) (sq_nonneg _)))
    _ = _ := by field_simp

theorem path_control {w : State} (hw : bounded q w) (h : Range q y) :
    PathBounds (q^2) (loss q) y (leftVar q y w) (timeBound q y w) (data q y w) := by
  obtain ⟨ha,hb,hc,hd,he⟩ := hw.precisions h
  have hx := h.x_pos
  have hz := h.speed
  have hp := (hw.diagonal h).1
  have hD := h.det_pos.trans_le (hw.determinant _)
  have hf := Sym.adj_nonneg hp hD.le (f₁ q w) (f₂ q w)
  have hg := Sym.adj_nonneg hp hD.le (g₁ q w) (g₂ q w)
  have hr := Sym.variation_nonneg hp hD.le (covVel q y w)
  refine ⟨ha,hb,hc,hd,he,div_nonneg hf (by positivity),
    div_nonneg (mul_nonneg hx.le hg) (by positivity),?_⟩
  have hh := score_le hf hg hr h.det_pos (hw.determinant _) (mul_pos hx hz) hx.le h.side.1
  unfold timeBound timeDen
  rw [mul_assoc ((lowerDet q y)^2),← mul_pow]
  exact hh

#print axioms path_control

end Arc

end
end Landau.Sharp
