module
public import Sharp.Orientation29Mean
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Orientation
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open Roll (Sign Pair cold blade turn coldAngle)
open March (Grid)
open BeamModel (beta)
open Branch (Word)
open Hinge (course course_fixed Fixed)
open Flex (Mat)
open scoped BigOperators Matrix
variable {T h t α : ℝ} {k i j : Fin d} {x u z : Space d}
    {g : Grid T} {n : ℕ} {G : ℕ → Grid T}

theorem defect_cont (k : Fin d) (x z : Space d) :
    Continuous (fun O : Mat d => defect k (O *ᵥ x) z) := by
  simp only [defect,Fintype.expect_eq_sum_div_card,cross,second,dotProduct]
  fun_prop

theorem defect_bound (k : Fin d) (x z : Space d) :
    ∃ M, ∀ g : Grid T, ∀ n, |errorTerm k g x z n| ≤ M := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  obtain ⟨M,hM⟩ := (Hinge.fixed_compact k).exists_bound_of_continuousOn
    (defect_cont k x z).continuousOn
  refine ⟨M,fun g n => ?_⟩
  unfold errorTerm
  refine (Finset.abs_expect_le _ _).trans (le_trans ?_
    (Fintype.expect_const (ι:=Word g.size (Pair d)) M).le)
  refine Finset.expect_le_expect fun c _ => ?_
  exact (Real.norm_eq_abs _).symm.le.trans (hM _ (course_fixed k g c n))

#print axioms defect_bound

end Orientation
end
end Landau.Sharp
