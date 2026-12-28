module
public import Sharp.Residual28Path
public import Sharp.Residual28Square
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

def spinCost (μ : Measure (Space d)) (k : Fin d) (t x c h κ : ℝ) (i : Fin d) :=
  2*(1/order d)*∑ j, off i j * angle (clockVar μ t j) (meanSq μ t j)
    (α μ k t x h κ j) (β k x κ j) (α μ k t x h κ i) c (star k j i)

def missingCost (μ : Measure (Space d)) (k : Fin d) (t x c h κ : ℝ) (i : Fin d) :=
  2*c*(1/order d)*∑ j, Turn.missing k i j *
    (load μ k t x h κ i-α μ k t x h κ i*clockTemp μ t j)

theorem load_as (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (k : Fin d) (x h κ : ℝ) (i : Fin d) :
    load μ k t x h κ i =
      α μ k t x h κ i * clockVar μ t i + β k x κ i * meanSq μ t i := by
  rw [load_split,numerator_eq hd hs k ht]

theorem angle_row (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (k : Fin d) (x c h κ z : ℝ) (i j : Fin d) :
    off i j * angle (clockVar μ t j) (meanSq μ t j) (α μ k t x h κ j) (β k x κ j)
      z c (star k j i) =
      off i j * floor μ k t x h κ j - 2*z*(off i j*load μ k t x h κ j) +
      z^2*(off i j*clockTemp μ t j) +
      c*(star k j i*load μ k t x h κ j - z*(star k j i*clockTemp μ t j)) +
      c^2/4*((star k j i)^2*clockTemp μ t j) := by
  rw [expand_angle,← load_as hd hs ht,← temp_parts]
  change off i j * (floor μ k t x h κ j - _ + _ + _ + _) = _
  linear_combination
    c*(load μ k t x h κ j-z*clockTemp μ t j)*off_star k i j +
      c^2/4*clockTemp μ t j*off_star_sq k i j

theorem spin_eq (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (k : Fin d) (x c h κ : ℝ) (i : Fin d) :
    spinCost μ k t x c h κ i =
    2*((1/order d)*others (floor μ k t x h κ) i -
      2*α μ k t x h κ i*((1/order d)*others (load μ k t x h κ) i) +
      (α μ k t x h κ i)^2*prescribed μ t i +
      c*(1/order d)*((∑ j, star k j i*load μ k t x h κ j) -
        α μ k t x h κ i * (∑ j, star k j i*clockTemp μ t j)) +
      (1/order d)*c^2/4 * ∑ j, (star k j i)^2 * clockTemp μ t j) := by
  unfold spinCost
  simp only [angle_row hd hs ht,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,off_sum]
  rw [pres_temp hd hs]
  ring

#print axioms spin_eq

end Delta

end Dual

end
end Landau.Sharp
