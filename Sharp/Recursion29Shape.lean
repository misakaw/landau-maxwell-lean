module
public import Sharp.Recursion29Noise
public import Sharp.Recursion29Symmetry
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
def LinMat (L : Space d → Mat d) := ∀ i j, Linear (fun u => L u i j)
def QuadMat (k : Fin d) (L : Space d → Mat d) := ∀ i j, Stable k (fun u => L u i j)

variable {L R : Space d → Mat d}

theorem swing_linear (k : Fin d) (a b : ℝ) : LinMat (fun u => swing k u a b) := by
  intro i j
  exact ⟨fun x y => congrArg (fun M : Mat d => M i j) (swing_add k x y a b),
    fun t x => congrArg (fun M : Mat d => M i j) (swing_smul k t x a b)⟩

theorem bend_stable (hd : 2 ≤ d) (k : Fin d) (a b c : ℝ) :
    QuadMat k (fun u => bend k u a b c) :=
  fun i j => (Stable.const k (diag k a b i j)).plus
    ((Linear.pair hd (Linear.coord i) (Linear.coord j) k).left c)

theorem QuadMat.const (k : Fin d) (A : Mat d) : QuadMat k (fun _ => A) :=
  fun _ _ => Stable.const _ _

theorem QuadMat.add (hL : QuadMat k L) (hR : QuadMat k R) :
    QuadMat k (fun u => L u+R u) := fun i j => (hL i j).plus (hR i j)

theorem QuadMat.vec (hL : QuadMat k L) (x : Space d) (i : Fin d) :
    Stable k (fun u => (L u *ᵥ x) i) :=
  Stable.sum (h:=fun u j => L u i j * x j) fun j => (hL i j).right _

theorem QuadMat.pair (hL : QuadMat k L) (A : Mat d) :
    QuadMat k (fun u => Recursion.pair (L u) A) := by
  intro i j
  simp only [Recursion.pair,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply]
  exact (Stable.sum (h:=fun u l => L u i l * A l j) (fun l => (hL i l).right _)).plus
    (Stable.sum (h:=fun u l => A i l * L u j l) (fun l => (hL j l).left _))

theorem LinMat.sandwich (hd : 2 ≤ d) (k : Fin d) (hL : LinMat L) (hR : LinMat R)
    (A : Mat d) :
    QuadMat k (fun u => L u * A * (R u)ᵀ) := by
  intro i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  refine Stable.sum (h:=fun u l => (∑ b, L u i b * A b l) * R u j l) fun l => ?_
  exact Linear.pair hd (Linear.sum (h:=fun u b => L u i b * A b l)
    (fun b => (hL i b).right _)) (hR j l) k

theorem LinMat.pushed (hd : 2 ≤ d) (k : Fin d) (hL : LinMat L) (hR : LinMat R)
    (C B : Mat d) :
    QuadMat k (fun u => Hinge.pushed (L u) (R u) C B) := by
  simp only [Hinge.pushed,add_mul]
  exact ((LinMat.sandwich hd k hR hL C).add (LinMat.sandwich hd k hL hL B)).add
    (LinMat.sandwich hd k hL hR C)

#print axioms LinMat.sandwich
#print axioms LinMat.pushed

end Recursion
end
end Landau.Sharp
