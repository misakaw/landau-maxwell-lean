module
public import Sharp.Arch29Jet
public import Sharp.Arch29Regular
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Arch
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Vista (clock damp cap normFactor chartUnit price Strip)
variable {T t r s u v ξ δ : ℝ} {i : ℕ} {g : Grid T}
open Flex (Mat)
open Sway (Track changeCov changeVec)
open scoped Matrix MatrixOrder
variable {x z L : Space d} {k : Fin d} {Q : Mat d}
open Branch Stage Roll
open Rim (Orth orbit later)
open Trace29 (pathHeatStep pathDriftStep rotatedFamily physicalStepVariance)
variable {m : Mesh d T} {w : m.Words}
variable (hd : 4 ≤ d) (hT : 0 < T) (hg : Flux.increasing m.grid)
  (hξ : ξ ∈ Ioo (0:ℝ) 1)

theorem rotate_diff {f : ℝ → ℝ} (hf : ContDiffAt ℝ 1 f ξ) (hp : 0 < f ξ)
    (h : ℝ) (p : Draw d) (k : Fin d) : Jet (fun r => rotate k h (f r) p) ξ := by
  apply Jet.mul _ (Jet.const _)
  intro a b
  have hs : ContDiffAt ℝ 1 (fun r => hotAngle (f r)) ξ :=
    (contDiffAt_const.mul hf).sqrt (mul_pos zero_lt_two hp).ne'
  simp only [turn,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  fun_prop

include hd hT hg hξ

theorem turns_diff (k : Fin d) (w : m.Words) (i : ℕ) :
    Jet (fun r => turns m k w r i) ξ := by
  by_cases hi : i < m.grid.size
  · simp only [turns,dite_eq_left hi]
    exact rotate_diff (f:=fun r => step d m.grid r i)
      ((τ_diff hd hT hξ hi).sub (τ_diff hd hT hξ hi.le))
      (step_pos hd hT hξ hi (hg i hi)) _ _ _
  simp only [turns,dite_eq_right hi]
  exact Jet.const _

theorem orbit_diff (k : Fin d) (w : m.Words) (i : ℕ) :
    Jet (fun r => orbit (turns m k w r) i) ξ := by
  induction i with
  | zero => exact Jet.const _
  | succ i ih => exact (turns_diff hd hT hg hξ k w i).mul ih

theorem tail_diff (k : Fin d) (w : m.Words) (i : Fin m.grid.size) :
    Jet (fun r => tail m k w r i) ξ :=
  (orbit_diff hd hT hg hξ k w _).mul (orbit_diff hd hT hg hξ k w _).transpose

#print axioms orbit_diff
#print axioms tail_diff

end Arch
end
end Landau.Sharp
