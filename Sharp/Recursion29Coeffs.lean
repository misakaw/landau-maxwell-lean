module
public import Sharp.Recursion29Shape
public import Sharp.Recursion29Coord
public import Sharp.Recursion29Input
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Recursion
variable {d : ℕ}

open Loom (Row Table Slots atWord applyTo)
open scoped BigOperators
variable {ι α β : Type*} {f g : Row ι → ℝ}
open Matrix (vecMulVec)
open Flex (Mat)
open Hinge (Coefs diag block motion tangent deposit carry pushed)
open scoped Matrix
variable {O A B : Mat d} {k i j : Fin d} {x u : Space d}
    {F : Space d → ℝ} {w v : Coefs} {a θ : ℝ}
open Roll (Sign Pair)
open Hinge (Fixed)
variable {z : Space d} {X : State d} {h : ℝ} {D : Data d}
theorem second_stable (hd : 2 ≤ d) (k : Fin d) (a : ℝ) (w v : Coefs)
    (X : State d) (i : Index d) :
    Stable k (fun u => second k a w v 0 u X i) := by
  have hp : LinMat (P k w) := swing_linear k _ _
  have hr : LinMat (Pdot k w v) := swing_linear k _ _
  have hq : QuadMat k (Q k w) := bend_stable hd k _ _ _
  have hs : QuadMat k (Qdot k w v) := bend_stable hd k _ _ _
  simp only [second,delta,deltaDot,zero_smul,add_zero]
  cases i with
  | one => exact Stable.const _ _
  | signal => exact Stable.const _ _
  | pos i => exact (hq.vec (mean X) i).plus (Stable.const _ _)
  | vel i => exact ((hs.vec (mean X) i).plus
      (hq.vec (velocity X) i)).plus (Stable.const _ _)
  | cov i j =>
    exact (((hq.pair (cov X)).add
      (LinMat.sandwich hd k hp hp (cov X))).add (QuadMat.const k (X .one • source k w))) i j
  | rate i j =>
    exact ((((hs.pair (cov X)).add (hq.pair (rate X))).add
      (LinMat.pushed hd k hp hr (cov X) (rate X))).add
        (QuadMat.const k (X .one • source k v))) i j

def leading (k : Fin d) (a : ℝ) (D : Data d) : Field d (Index d) :=
  fun u => table (first k a D.2.1 D.2.2.1 D.2.2.2 u)

def trailing (k : Fin d) (a : ℝ) (D : Data d) : Field d (Index d) :=
  fun u => table (second k a D.2.1 D.2.2.1 D.1 u)

theorem leading_linear (k : Fin d) (a : ℝ) (D : Data d) : First (leading k a D) :=
  fun i j => noise_linear k a _ _ _ (basis j) i

theorem trailing_stable (hd : 2 ≤ d) (k : Fin d) (a : ℝ)
    (hD : D.1 = 0) : Second k (trailing k a D) := by
  intro i j
  simp only [trailing,hD,table]
  exact second_stable hd _ _ _ _ _ _

theorem step_eq (k : Fin d) (a : ℝ) (D : Data d) (u : Space d) (X : State d) :
    applyTo (Loom.step D.1 (leading k a D u) (trailing k a D u)) X =
      update k a D.2.1 D.2.2.1 D.1 D.2.2.2 u X :=
  eval_step (first_linear k a D.2.1 D.2.2.1 D.2.2.2 u)
    (second_linear k a D.2.1 D.2.2.1 D.1 u) _ _

#print axioms leading_linear
#print axioms trailing_stable
#print axioms step_eq

end Recursion
end
end Landau.Sharp
