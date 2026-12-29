module
public import Sharp.ShadowLaw29Affine
public import Sharp.TangentPositions28
public import Sharp.March29Converge
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace ShadowLaw
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Tangent (base side)
open scoped Matrix BigOperators
variable {q : ℕ} {k i j : Fin (q+1)} {n N : ℕ}
    {r s t b l h θ : ℝ} {x u z v : Space (q+1)}
open Landau.Sharp.Tangent (left proc localStep)
variable {g : Grid 1} {H : ℕ → Grid 1}
variable (E : Experiment (q+1))

def times (g : Grid 1) (i : ℕ) := g.time (min i g.size)

theorem times_at (hi : N ≤ g.size) : times g N = g.time N :=
  congrArg g.time (min_eq_left hi)

theorem first (g : Grid 1) : times g 0 = 0 := (times_at (Nat.zero_le _)).trans g.first
theorem last (g : Grid 1) : times g g.size = 1 := (times_at le_rfl).trans g.last

theorem partitions (hh : March.Fine H) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, Partition (times (H j)) (H j).size 1 δ := by
  filter_upwards [hh δ hδ] with j hj
  refine ⟨first _,last _,fun i a h => (H j).le_time (min_le_min_right _ h)
    (min_le_right _ _),?_⟩
  intro i hi
  rw [times_at (show i+1 ≤ (H j).size from hi),times_at hi.le]
  exact (hj i hi).le

theorem mean_square (he : E.ContinuousPaths) (hh : March.Fine H)
    (k : Fin (q+1)) (c : ℝ) (v : Space (q+1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      Integrable (fun w => r2 (proc E k c v 1 w -
        left E k c v (times (H j)) (H j).size w)) E.P ∧
      (∫ w, r2 (proc E k c v 1 w - left E k c v (times (H j)) (H j).size w) ∂E.P) < ε := by
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := (Tangent.solves E he k c v).limit 1 zero_le_one ε hε
  exact (partitions hh hδ).mono fun j hj => hu _ _ hj

theorem axial_limit (he : E.ContinuousPaths) (hh : March.Fine H)
    (k : Fin (q+1)) (c : ℝ) (v : Space (q+1)) :
    TendstoInMeasure E.P (fun j w => left E k c v (times (H j)) (H j).size w k)
      atTop (fun w => proc E k c v 1 w k) := by
  apply Tangent.MeanSquare.in_measure
  refine Tangent.meanSquare_of_coord (i:=k) (mean_square E he hh k c v)
    ((measurable_pi_apply k).comp (Tangent.proc_meas E k c v 1)) ?_
    (fun _ => ae_of_all _ fun _ => rfl)
  intro n
  simp only [Tangent.left_eq,Finset.sum_apply]
  exact Finset.measurable_fun_sum _ fun _ _ => Tangent.hot_meas E k c v _ _

theorem side_eq (he : E.ContinuousPaths) (hq : 0 < q) (k : Fin (q+1))
    (c : ℝ) (v : Space (q+1)) (hi : N ≤ g.size) :
    ∀ᵐ w ∂E.P, side k (proc E k c v (g.time N) w) =
      side k (left E k c v (times g) N w) := by
  filter_upwards [Tangent.side_law E he hq k c v (g.mem hi).1,Tangent.D_zero E k (v k)]
    with w hw hz
  rw [hw]
  funext i
  simp only [side,Tangent.cold_sum E hq,first,times_at hi,hz,Pi.zero_apply,sub_zero,
    Pi.smul_apply,smul_eq_mul]

#print axioms partitions
#print axioms axial_limit
#print axioms side_eq

end ShadowLaw
end
end Landau.Sharp
