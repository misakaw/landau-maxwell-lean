module
public import Sharp.Arch29Spin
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
variable {U V : ℝ → Mat d} {Z : ℝ → Space d}

def Jet (U : ℝ → Mat d) (ξ : ℝ) : Prop :=
  ∀ a b, ContDiffAt ℝ 1 (fun r => U r a b) ξ

namespace Jet

theorem const (Q : Mat d) : Jet (fun _ => Q) ξ := fun _ _ => contDiffAt_const

theorem mul (hu : Jet U ξ) (hv : Jet V ξ) : Jet (fun r => U r*V r) ξ := by
  intro a b
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun i _ => (hu a i).mul (hv i b)

theorem transpose (hu : Jet U ξ) : Jet (fun r => (U r)ᵀ) ξ :=
  fun a b => hu b a

theorem diagonal (hz : ∀ b, ContDiffAt ℝ 1 (fun r => Z r b) ξ) :
    Jet (fun r => Matrix.diagonal (Z r)) ξ := by
  intro a b
  by_cases h : a=b
  · subst b
    simpa only [Matrix.diagonal_apply_eq] using hz a
  simp only [Matrix.diagonal_apply_ne _ h]
  exact contDiffAt_const

theorem mv (hu : Jet U ξ) (hz : ∀ b, ContDiffAt ℝ 1 (fun r => Z r b) ξ)
    (a : Fin d) : ContDiffAt ℝ 1 (fun r => (U r *ᵥ Z r) a) ξ := by
  simp only [Matrix.mulVec,dotProduct]
  exact ContDiffAt.sum fun i _ => (hu a i).mul (hz i)

theorem sum {ι : Type*} [Fintype ι] {F : ℝ → ι → Mat d}
    (h : ∀ i, Jet (fun r => F r i) ξ) : Jet (fun r => ∑ i, F r i) ξ := by
  intro a b
  simp only [Matrix.sum_apply]
  exact ContDiffAt.sum fun i _ => h i a b

theorem family {ι : Type*} [Fintype ι] {F : ℝ → ι → Mat d} {A : ℝ → ι → Space d}
    (h : ∀ i, Jet (fun r => F r i) ξ)
    (ha : ∀ i b, ContDiffAt ℝ 1 (fun r => A r i b) ξ) :
    Jet (fun r => rotatedFamily (F r) (A r)) ξ :=
  sum (F:=fun r i => Trace29.rotatedDiag (F r i) (A r i))
    fun i => ((h i).mul (diagonal (Z:=fun r => A r i) (ha i))).mul (h i).transpose

theorem change (hu : Jet U ξ) (hz : ∀ b, ContDiffAt ℝ 1 (fun r => Z r b) ξ) :
    Jet (fun r => changeCov (Z r) (U r)) ξ :=
  ((diagonal hz).mul hu).mul (diagonal hz)

end Jet

#print axioms Jet.family
#print axioms Jet.mv

end Arch
end
end Landau.Sharp
