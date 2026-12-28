module
public import Sharp.Drift28Heat
public import Sharp.Response28Projection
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

open Landau.Velocity.Walk

namespace Ray

variable [NeZero d] {ι : Type*} [Fintype ι] {B : Cloud ι d}

def side (k : Fin d) (i : Fin d) : ℝ := if i=k then 0 else 1

def response (μ : Measure (Space d)) (k : Fin d) (t : ℝ) (q b : Space d) :=
  ∑ i, (q i * Jpool μ k t i + b i * side k i * meanSq μ t i)

omit [NeZero d] in
theorem linear_poly (b : Space d) : Poly 2 (fun x => ∑ i, b i*x i) :=
  Poly.sum (F:=fun i x => b i*x i) Finset.univ fun i _ =>
    ((Poly.variable i).smul _).mono (by decide)

theorem linear_side (E : Experiment d) (hd : 2 ≤ d) (hs : Standard B.start)
    (hr : Rich B.start) (ht : 0 < t) (k : Fin d) (b : Space d) (j : ι) :
    action B.start (B.z j) (Shift.off k (B.z j)) t
      (fun x => ∑ i, b i * center B t j i * x i) =
      ∑ i, b i * side k i * (center B t j i)^2 := by
  rw [action_off_linear E hd hs hr (fun i => b i * center B t j i)
    _ _ _ ht.le, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i=k
  · simp [side,hi]
  simp only [side,ite_eq_right hi,center]
  ring

theorem offset_side (E : Experiment d) (hd : 2 ≤ d) (hs : Standard B.start)
    (hr : Rich B.start) (ht : 0 < t) (k : Fin d) (q b : Space d) :
    (∑ j, B.p j * terminal E B.start (B.z j) (Shift.off k (B.z j)) t
      (offset q (fun i => b i * center B t j i))) =
      response B.start k t q b := by
  have hh (j : ι) :
      terminal E B.start (B.z j) (Shift.off k (B.z j)) t
        (offset q (fun i => b i * center B t j i)) =
      action B.start (B.z j) (Shift.off k (B.z j)) t (quad q) +
        ∑ i, b i * side k i * (center B t j i)^2 := by
    rw [terminal_poly E hd hs hr ht _ _ (offset_poly _ _)]
    unfold offset
    rw [action_add E hd hs hr ht.le (quad_poly _) (linear_poly _),linear_side E hd hs hr ht]
  simp only [hh,mul_add,Finset.sum_add_distrib]
  rw [pool_action_quadratic_projection B E hd hs hr k q t ht.le,response,Finset.sum_add_distrib]
  congr 1
  rw [← center_pool]
  simp only [Finset.mul_sum,pool]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

#print axioms offset_side

end Ray

end Dual

end
end Landau.Sharp
