module
public import Sharp.LimitCost29Read
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace LimitCost
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open Flex (Mat)
open Arch (units time amount)
open Keel (low high)
open Hinge (precision adjusted corrected split)
open scoped Matrix BigOperators
variable {T ξ δ a b v : ℝ} {k i j : Fin d} {x : Space d}
open Moment (Series Read Test Computes combine)
open Recursion (Index State mean velocity cov rate)
abbrev MatTest (d : ℕ) := ℝ → State d → Mat d
abbrev VecTest (d : ℕ) := ℝ → State d → Space d
abbrev MatPrice (d : ℕ) := Fin d → Fin d → Price d
abbrev VecPrice (d : ℕ) := Fin d → Price d

def times (P Q : MatPrice d) (i j : Fin d) : Price d :=
  fun V => ∑ l, combine (P i l) (Q l j) V

def applyVec (P : MatPrice d) (z : VecPrice d) (i : Fin d) : Price d :=
  fun V => ∑ l, combine (P i l) (z l) V

def pair (z u : VecPrice d) : Price d :=
  fun V => ∑ i, combine (z i) (u i) V

def trace (P : MatPrice d) : Price d :=
  fun V => ∑ i, P i i V

def MatReads (ξ : ℝ) (A : MatTest d) (P : MatPrice d) :=
  ∀ i j, Computes ξ (fun t X => A t X i j) (P i j)

def VecReads (ξ : ℝ) (x : VecTest d) (z : VecPrice d) :=
  ∀ i, Computes ξ (fun t X => x t X i) (z i)

variable {A B : MatTest d} {P Q : MatPrice d} {u w : VecTest d} {z y : VecPrice d}

theorem MatReads.mul (ha : MatReads ξ A P) (hb : MatReads ξ B Q) :
    MatReads ξ (fun t X => A t X * B t X) (times P Q) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Computes.sum (F:=fun l t X => A t X i l * B t X l j)
    (U:=fun l => combine (P i l) (Q l j)) _ (fun l => (ha i l).mul (hb l j))

theorem MatReads.applyVec (ha : MatReads ξ A P) (hu : VecReads ξ u z) :
    VecReads ξ (fun t X => A t X *ᵥ u t X) (LimitCost.applyVec P z) := by
  intro i
  simp only [Matrix.mulVec,dotProduct]
  exact Computes.sum (F:=fun l t X => A t X i l * u t X l)
    (U:=fun l => combine (P i l) (z l)) Finset.univ (fun l => (ha i l).mul (hu l))

theorem VecReads.pair (hu : VecReads ξ u z) (hw : VecReads ξ w y) :
    Computes ξ (fun t X => u t X ⬝ᵥ w t X) (LimitCost.pair z y) :=
  Computes.sum (F:=fun i t X => u t X i * w t X i)
    (U:=fun i => combine (z i) (y i)) _ (fun i => (hu i).mul (hw i))

theorem MatReads.trace (ha : MatReads ξ A P) :
    Computes ξ (fun t X => Matrix.trace (A t X)) (LimitCost.trace P) :=
  Computes.sum (F:=fun i t X => A t X i i) (U:=fun i => P i i) _ (fun i => ha i i)

#print axioms MatReads.mul
#print axioms MatReads.applyVec
#print axioms VecReads.pair
#print axioms MatReads.trace

end LimitCost
end
end Landau.Sharp
