module
public import Sharp.Drift28Pair
public import Sharp.Drift28Gauge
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

namespace Delta

theorem project (I V B H p J χ r h κ : ℝ) (hp : 0 < p) (hv : 0 < V) (hr : 0 < r)
    (α β q b : ℝ) (hα : α = (r*H + h + κ*(J-χ*B))/V) (hβ : β = -2*r+κ*χ)
    (hq : q = p*α - 1/V) (hb : b = -q + p*β) :
    (1/p) * (I + 2*q + q^2*(V+B) + (2*q*b+b^2)*B) -
      2*r*(q * (H-2*B+h/r) - 2*b*B) - 2*κ * (q*J + b*χ*B) =
    (1/p)*(I-1/V) + 2*α - p*(α^2*V+β^2*B) := by
  have ha : r*H+h+κ*(J-χ*B) = α*V := by rw [hα];field_simp
  have he : 2*r*(q * (H-2*B+h/r) - 2*b*B) + 2*κ*(q*J+b*χ*B) =
      2*q*α*V+2*(q+b)*β*B := by
    rw [hβ]
    linear_combination (norm := (field_simp;ring)) 2*q*ha
  rw [sub_sub,he,hb,hq]
  field_simp
  ring

theorem change_offset (hd : 2 ≤ d) (hs : Standard μ) (t r h : ℝ) (i : Fin d) :
    changeRate (offset (prescribed μ t) r h) (clockTemp μ t) i =
      clockVarHalf μ t i - 2*meanSq μ t i + h/r := by
  rw [← change_rate hd hs]
  unfold changeRate offset
  ring

def α (μ : Measure (Space d)) (k : Fin d) (t r h κ : ℝ) (i : Fin d) :=
  (r * clockVarHalf μ t i + h + κ*(Ray.Jpool μ k t i - Ray.side k i * meanSq μ t i)) /
    clockVar μ t i
def β (k : Fin d) (r κ : ℝ) (i : Fin d) := -2*r+κ*Ray.side k i
def floor (μ : Measure (Space d)) (k : Fin d) (t r h κ : ℝ) (i : Fin d) :=
  (α μ k t r h κ i)^2 * clockVar μ t i + (β k r κ i)^2 * meanSq μ t i

def tilt (μ : Measure (Space d)) (k : Fin d) (t r h κ : ℝ) (p : Space d) (i : Fin d) :=
  p i * α μ k t r h κ i - 1/clockVar μ t i
def bias (μ : Measure (Space d)) (k : Fin d) (t r h κ : ℝ) (p : Space d) (i : Fin d) :=
  -tilt μ k t r h κ p i + p i * β k r κ i

theorem balance_projected (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (k : Fin d) (I p : Space d) (hp : ∀ i, 0 < p i) (hr : 0 < r) (h κ : ℝ) :
    balance (offset (prescribed μ t) r h) p (tilt μ k t r h κ p)
      (bias μ k t r h κ p) I (clockTemp μ t) (meanSq μ t) r -
      2*κ*Ray.response μ k t (tilt μ k t r h κ p) (bias μ k t r h κ p) =
    ∑ i, ((1/p i)*(I i-1/clockVar μ t i) + 2*α μ k t r h κ i -
      p i*floor μ k t r h κ i) := by
  unfold balance Ray.response
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : clockTemp μ t i = clockVar μ t i + meanSq μ t i := by
    unfold clockVar meanSq
    ring
  rw [change_offset hd hs,he]
  exact project _ _ _ _ _ _ _ _ _ _ (hp i) (clockVar_pos hd hs ht i) hr
    _ _ _ _ rfl rfl rfl rfl

#print axioms balance_projected

end Delta

end Dual

end
end Landau.Sharp
