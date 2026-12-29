module
public import Sharp.SplitHeat29End
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular
variable {n m l : ℕ} {f g : Space d → ℝ} {i j k : Fin d}

namespace SplitHeat
open Turn

namespace Orbit

/-- Total weight and weighted coordinate differences for the rotations
inside the transverse subspace. -/
def fraction (k i : Fin d) := (1/order d)*∑ j, missing k i j
def spread (k : Fin d) (T : Space d) (i : Fin d) :=
  (1/order d)*∑ j, missing k i j*(T i-T j)

def toll (k : Fin d) (T B q b : Space d) :=
  ∑ i, (q i*spread k T i + b i*fraction k i*B i)

theorem scalar (I V B H p J χ r h κ W w : ℝ) (hp : 0 < p) (hv : 0 < V) (hr : 0 < r)
    (α β q b : ℝ) (hα : α = (r*H + h + κ*(J-χ*B) + r*(W-w*B))/V)
    (hβ : β = -2*r+κ*χ+r*w)
    (hq : q = p*α - 1/V) (hb : b = -q + p*β) :
    (1/p) * (I + 2*q + q^2*(V+B) + (2*q*b+b^2)*B) -
      2*r*(q * (H-2*B+h/r) - 2*b*B) - 2*κ * (q*J + b*χ*B) - 2*r*(q*W+b*w*B) =
    (1/p)*(I-1/V) + 2*α - p*(α^2*V+β^2*B) := by
  have ha : r*H+h+κ*(J-χ*B)+r*(W-w*B) = α*V := by rw [hα];field_simp
  have he : 2*r*(q * (H-2*B+h/r) - 2*b*B) + 2*κ*(q*J+b*χ*B)+2*r*(q*W+b*w*B) =
      2*q*α*V+2*(q+b)*β*B := by
    rw [hβ]
    linear_combination (norm := (field_simp;ring)) 2*q*ha
  rw [add_assoc] at he
  rw [sub_sub,sub_sub,he,hb,hq]
  field_simp
  ring

def α (μ : Measure (Space d)) (k : Fin d) (t r h κ : ℝ) (i : Fin d) :=
  (r*clockVarHalf μ t i + h + κ*(Ray.Jpool μ k t i-Ray.side k i*meanSq μ t i) +
    r*(spread k (clockTemp μ t) i - fraction k i*meanSq μ t i)) / clockVar μ t i
def β (k : Fin d) (r κ : ℝ) (i : Fin d) := -2*r+κ*Ray.side k i+r*fraction k i
def floor (μ : Measure (Space d)) (k : Fin d) (t r h κ : ℝ) (i : Fin d) :=
  (α μ k t r h κ i)^2*clockVar μ t i+(β k r κ i)^2*meanSq μ t i

#print axioms scalar

end Orbit

end SplitHeat
end Dual
end
end Landau.Sharp
