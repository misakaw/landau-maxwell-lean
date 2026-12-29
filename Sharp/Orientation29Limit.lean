module
public import Sharp.Orientation29Bound
public import Sharp.Orientation29Scalar
public import Sharp.Vista29Rotation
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
variable {I : ℕ → ℕ}

theorem factor_limit (hd : 4 ≤ d) (hG : March.Fine G) (hi : ∀ m, I m ≤ (G m).size) :
    Tendsto (fun m => factor d (G m) (I m) - Vista.rho (beta d) ((G m).time (I m)))
      atTop (𝓝 0) := by
  have hn : damping d 0 < 0 := by
    rw [damping,sincSq_zero,mul_one]
    exact neg_neg_of_pos (Arch.gap hd)
  have hh := scalar_limit (X:=fun m => factor d (G m)) (R:=fun _ _ => 0)
    (M:=0) (z:=1) (J:=fun _ => 0) hG (damping_cont d) continuous_const hn
    (by simp) (fun _ => rfl) (by intros; rw [factor];ring) hi
  simpa only [damping,sincSq_zero,mul_one,Vista.rho] using hh

theorem square_limit (hd : 2 ≤ d) (hG : March.Fine G) (hx : x k = 0) (hz : z k = 0) :
    Tendsto (fun m => square k (G m) x z (G m).size) atTop
      (𝓝 (Real.exp (-2*T)*((x ⬝ᵥ z)^2-offset d x z))) := by
  obtain ⟨M,hM⟩ := defect_bound (T:=T) k x z
  have hh := scalar_limit (X:=fun m => square k (G m) x z)
    (R:=fun m => errorTerm k (G m) x z) (M:=M) (z:=(x ⬝ᵥ z)^2-offset d x z)
    (F:=fun h => -2*sincSq d h) (J:=fun h => (scaleSq d h)^2)
    (I:=fun m => (G m).size) hG (continuous_const.mul (sincSq_cont d))
    ((scaleSq_cont d).pow 2) (by norm_num) (fun m i _ => hM _ i)
    (fun _ => square_zero _ _ _ _) (fun _ _ hi => square_succ hd hx hz hi)
    (fun _ => le_rfl)
  simp only [sincSq_zero,mul_one,March.Grid.last] at hh
  exact tendsto_iff_dist_tendsto_zero.mpr (by
    simp only [Real.dist_eq]
    simpa only [abs_zero] using hh.abs)

#print axioms factor_limit
#print axioms square_limit

end Orientation
end
end Landau.Sharp
