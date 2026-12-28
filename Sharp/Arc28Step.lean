module
public import Sharp.Arc28Jet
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

/-- Coefficients of the rotation and the traceless part of the
Gaussian covariance. q denotes exp(-time) at the start of the step. -/
def r₁ (h : ℝ) := -(2-h)
def i₁ (h : ℝ) := 1-h
def r₂ (h : ℝ) := -(2-h)*(1+2*(1-h)^2)
def i₂ (h : ℝ) := 2*(1-h)^3
def source (q h : ℝ) := q^8*(2-h)*(1-h)^2*(1+(1-h)^2+(1-h)^4)/3

def dr₁ (q h : ℝ) := -2*q*(1-h)^2
def di₁ (q h : ℝ) := q*(1-h)*((1-h)^2/(2-h)-h)
def dr₂ (q h : ℝ) := q*(2*(1-h)^2-8*(1-h)^4)
def di₂ (q h : ℝ) := 2*q*(1-h)^3*((1-h)^2/(2-h)-3*h)
def dsource (q h : ℝ) :=
  -8*(1-q)*source q h+q^9*(8*(1-h)^8-2*(1-h)^2)/3

/-- The parameter k is 1 for the actual step and is allowed to vary
so that uniform error estimates can use a homogeneous rescaling. -/
def jets (q h k : ℝ) (w : State) : Coord → Jet
  | .zr => ⟨w .zr, r₁ h*w .zr, -i₁ h*w .zi⟩
  | .zi => ⟨w .zi, r₁ h*w .zi, i₁ h*w .zr⟩
  | .lr => ⟨w .lr, r₂ h*w .lr+source q h*k, -i₂ h*w .li⟩
  | .li => ⟨w .li, r₂ h*w .li, i₂ h*w .lr⟩
  | .dzr => ⟨w .dzr, r₁ h*w .dzr+dr₁ q h*w .zr, -i₁ h*w .dzi-di₁ q h*w .zi⟩
  | .dzi => ⟨w .dzi, r₁ h*w .dzi+dr₁ q h*w .zi, i₁ h*w .dzr+di₁ q h*w .zr⟩
  | .dlr => ⟨w .dlr, r₂ h*w .dlr+dr₂ q h*w .lr+dsource q h*k,
      -i₂ h*w .dli-di₂ q h*w .li⟩
  | .dli => ⟨w .dli, r₂ h*w .dli+dr₂ q h*w .li, i₂ h*w .dlr+di₂ q h*w .lr⟩

def initial : State
  | .zr => 1
  | _ => 0

def step (q h e : ℝ) (w : State) : State := fun i => (jets q h 1 w i).eval h e

def drift (I : List Coord) (q h k : ℝ) (w : State) := (monomial h (jets q h k w) I).drift

theorem jets_base (q h k : ℝ) (w : State) : (fun i => (jets q h k w i).base) = w := by
  funext i
  cases i <;> rfl

theorem jets_scale (q h k t : ℝ) (w : State) :
    jets q h (t*k) (t • w) = fun i => (jets q h k w i).scale t := by
  funext i
  cases i <;> simp only [jets,Jet.scale,Pi.smul_apply,smul_eq_mul] <;> congr 1 <;> ring

theorem drift_scale (I : List Coord) (q h k t : ℝ) (w : State) :
    drift I q h (t*k) (t • w) = t^I.length*drift I q h k w := by
  rw [drift,jets_scale,mono_scale]
  rfl

theorem step_average (w : State) (I : List Coord) {e : ℝ} (he : e^2 = h*(2-h)) :
    (mono (step q h e w) I + mono (step q h (-e) w) I)/2 =
      mono w I + h*drift I q h 1 w := by
  unfold step drift
  rw [mono_average (jets q h 1 w) he I,jets_base]

#print axioms step_average
#print axioms drift_scale

end Arc

end
end Landau.Sharp
