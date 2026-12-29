module
public import Sharp.Rim29Path
public import Sharp.Trace29PathWeights
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Rim
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open Branch Stage Roll
open Flex (Mat)
open Trace29 (rotatedDiag rotatedFamily)
open scoped Matrix BigOperators
variable {μ : Measure (Space d)} {T r t h s : ℝ}
  {x z : Space d} {k : Fin d} {i n : ℕ} {A B : Mat d} {g : Grid T}
open Trace29 (pathHeatStep pathDriftStep physicalStepVariance rotatedPerturbation)
open BeamModel (beta)
variable {δ θ : ℝ} {a : Space d}

def weight (g : Grid T) (i : Fin g.size) := pathHeatStep T g.time i
def drift (d : ℕ) (g : Grid T) (i : Fin g.size) := pathDriftStep (beta d) T g.time i

theorem weight_total (g : Grid T) : ∑ i, weight g i = scale T := by
  rw [← Trace29.pathHeat_partition g.time g.first g.last]
  exact Fin.sum_univ_eq_sum_range (pathHeatStep T g.time) _

theorem drift_total (hd : 2 ≤ d) (g : Grid T) : ∑ i, drift d g i = Chord.driftWidth d T := by
  rw [← Trace29.pathDrift_partition_width hd g.time g.first g.last]
  exact Fin.sum_univ_eq_sum_range (pathDriftStep (beta d) T g.time) _

theorem drift_bounds (hd : 2 ≤ d) (g : Grid T) (i : Fin g.size) :
    drift d g i ∈ Icc (0:ℝ) (weight g i) :=
  ⟨Trace29.pathDriftStep_nonneg (BeamModel.j_pos hd).le (g.asc i i.isLt),
    Trace29.pathDriftStep_le_pathHeatStep (BeamModel.j_pos hd).le
      (g.mem i.isLt.le).1 (g.asc i i.isLt)⟩

theorem end_width (hd : 2 ≤ d) (μ : Measure (Space d)) (hg : Flux.increasing g)
    (i : Fin g.size) (b : Fin d) :
    injection (Flux.mesh μ g) T i b =
      weight g i + (diffusivity μ b-1)*drift d g i := by
  have he := Trace29.pathHeatStep_scaled_interval T _ _ g.time i rfl (g.shift i).symm
  have hf := Trace29.pathDriftStep_scaled_interval hd T _ _ g.time i rfl (g.shift i).symm
  change Real.exp (-2*(T-g.time (i.val+1))) *
    (g.dt i*(2*Flux.part d (g.dt i) (prescribed μ (g.time i) b))) =
    pathHeatStep T g.time i + (diffusivity μ b-1)*pathDriftStep (beta d) T g.time i
  rw [← g.shift i,← mul_assoc (g.dt i),mul_comm (g.dt i),Flux.part_eq d (hg i i.isLt),
    prescribed,← he,← hf]
  ring

/-- A single affine path in the coefficient of each cold direction. -/
def variance (k : Fin d) (g : Grid T) (δ : ℝ) (a : Space d) (θ : ℝ)
    (i : Fin g.size) (b : Fin d) :=
  physicalStepVariance k (weight g i) (drift d g i) δ (beta d) θ a b

structure Match (μ : Measure (Space d)) (k : Fin d) (δ : ℝ) (a : Space d) : Prop where
  axis : diffusivity μ k = δ
  off : ∀ b, b ≠ k → diffusivity μ b-1 = beta d*(1-δ) + a b

theorem Match.width (hm : Match μ k δ a) (hd : 2 ≤ d) (hg : Flux.increasing g)
    (i : Fin g.size) : injection (Flux.mesh μ g) T i = variance k g δ a 1 i := by
  funext b
  rw [end_width hd μ hg,variance,physicalStepVariance]
  by_cases hb : b = k
  · rw [ite_eq_left hb,hb,hm.axis]
    ring
  rw [ite_eq_right hb,hm.off _ hb]
  ring

theorem Match.path (hm : Match μ k δ a) (hd : 2 ≤ d) (hg : Flux.increasing g)
    (x : Space d) (w : (Flux.mesh μ g).Words) :
    ((Flux.mesh μ g).finalNode k x w).1.Q =
      rotatedFamily (Path.O (Flux.mesh μ g) k w) (variance k g δ a 1) := by
  rw [Path.cov _ _ _ hd]
  exact congrArg (rotatedFamily _) (funext fun i => hm.width hd hg i)

#print axioms end_width
#print axioms Match.path

end Rim
end
end Landau.Sharp
