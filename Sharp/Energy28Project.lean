module
public import Sharp.Energy28Labels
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

theorem project_scalar (I V B H p r : ℝ) (hp : 0 < p) (hv : 0 < V)
    (α q b : ℝ) (hα : α = r * H / V) (hq : q = p*α - 1/V) (hb : b = -q - 2*p*r) :
    (1/p) * (I + 2*q + q^2*(V+B) + (2*q*b+b^2)*B) -
      2*r*(q * (H-2*B) - 2*b*B) =
    (1/p)*(I-1/V) + 2*α - p*(α^2*V+4*r^2*B) := by
  subst b q α
  field_simp
  ring

theorem change_rate (hd : 2 ≤ d) (hs : Standard μ) (t : ℝ) (i : Fin d) :
    changeRate (prescribed μ t) (clockTemp μ t) i =
      clockVarHalf μ t i - 2*meanSq μ t i := by
  have hT : (∑ i, clockTemp μ t i) = (d:ℝ) := by
    simp only [clockTemp,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
      hs.trace,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,sub_self,mul_zero,add_zero]
  unfold changeRate others clockVarHalf meanSq
  rw [hT]
  have hp := order_pos hd
  unfold prescribed clockTemp diffusivity relaxationRate
  field_simp
  unfold order
  ring

def coef (μ : Measure (Space d)) (t r : ℝ) (i : Fin d) :=
  r * clockVarHalf μ t i / clockVar μ t i

def floorCost (μ : Measure (Space d)) (t r : ℝ) (i : Fin d) :=
  (coef μ t r i)^2 * clockVar μ t i + 4*r^2*meanSq μ t i

def linearPart (μ : Measure (Space d)) (t r : ℝ) (p : Space d) (i : Fin d) :=
  p i * coef μ t r i - 1/clockVar μ t i

def basePart (μ : Measure (Space d)) (t r : ℝ) (p : Space d) (i : Fin d) :=
  -linearPart μ t r p i - 2*p i*r

theorem balance_project (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (I p : Space d) (hp : ∀ i, 0 < p i) (r : ℝ) :
    balance (prescribed μ t) p (linearPart μ t r p) (basePart μ t r p)
      I (clockTemp μ t) (meanSq μ t) r =
    ∑ i, ((1/p i)*(I i-1/clockVar μ t i) + 2*coef μ t r i - p i*floorCost μ t r i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : clockTemp μ t i = clockVar μ t i + meanSq μ t i := by
    unfold clockVar meanSq
    ring
  rw [change_rate hd hs t i,he]
  exact project_scalar _ _ _ _ _ _ (hp i) (clockVar_pos hd hs ht i) _ _ _ rfl rfl rfl

#print axioms change_rate
#print axioms balance_project

end Dual

end
end Landau.Sharp
