module
public import Sharp.Hinge29Fixed
public import Sharp.Intrinsic29Rate
public import Sharp.Arch29Spin
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Hinge
variable {d : ℕ}

open Flex (Mat)
open Rim (Orth orbit)
open Matrix (vecMulVec)
open Roll (blade turn unit)
open scoped Matrix
variable {A B O Q : Mat d} {x u z : Space d} {i j k : Fin d}
    {a b c t h s r α : ℝ}
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Intrinsic
variable {T ξ l θ δ : ℝ}
open Roll (Draw Pair Sign cold coldAngle hot hotAngle)
open Branch (Word Mesh)
variable {g : Grid T} {m : Mesh d T} {w : m.Words} {n N : ℕ}
/-- Cold and sign draws in precisely the same chronological order. -/
def zip (d N : ℕ) : Word N (Pair d) × Word N (Sign d) ≃ Word N (Draw d) where
  toFun p i := (p.1 i,p.2 i)
  invFun p := (fun i => (p i).1, fun i => (p i).2)
  left_inv _ := rfl
  right_inv _ := rfl

def coldStep (k : Fin d) (g : Grid T) (c : Word g.size (Pair d)) (n : ℕ) :=
  if hn : n < g.size then
    turn (cold k (c ⟨n,hn⟩).1 (c ⟨n,hn⟩).2) (coldAngle d (g.dt n))
  else 1

def course (k : Fin d) (g : Grid T) (c : Word g.size (Pair d)) :=
  orbit (coldStep k g c)

theorem course_fixed (k : Fin d) (g : Grid T) (c : Word g.size (Pair d)) (n : ℕ) :
    Fixed k (course k g c n) := by
  refine Fixed.orbit (fun i => ?_) n
  unfold coldStep
  split
  · exact cold_fixed _ _ _ _
  exact Fixed.one _

def pull (k : Fin d) (O : Mat d) (σ : Sign d) :=
  Oᵀ *ᵥ unit k σ

theorem pull_zero (ho : Fixed k O) (σ : Sign d) :
    pull k O σ k = 0 := by rw [pull,ho.rev.coord];simp [unit]

theorem pull_norm (hd : 2 ≤ d) (ho : Fixed k O) (σ : Sign d) :
    pull k O σ ⬝ᵥ pull k O σ = 1 :=
  (ho.rev.dot _ _).trans (Roll.unit_length hd k σ)

def node (d : ℕ) (g : Grid T) (n : ℕ) := Arch.fraction d T (g.time n)
def root (d : ℕ) (g : Grid T) (n : ℕ) :=
  Real.sqrt (node d g (n+1) - node d g n)

theorem root_sq (hd : 4 ≤ d) (hT : 0 < T) (hn : n < g.size) :
    root d g n ^ 2 = (grid hd hT g).dt n :=
  Real.sq_sqrt ((grid hd hT g).nonneg hn)

theorem node_shift (hd : 4 ≤ d) (hT : 0 < T) (hn : n < g.size) :
    node d g n + root d g n ^ 2 = node d g (n+1) := by
  rw [root_sq hd hT hn]
  exact (grid hd hT g).shift n

theorem node_valid (hd : 4 ≤ d) (hT : 0 < T) (hn : n < g.size)
    (hξ : ξ ∈ Ico (0:ℝ) 1) :
    Valid ξ (node d g n) (root d g n ^ 2) := by
  rw [root_sq hd hT hn]
  exact valid_step hξ (grid hd hT g) hn

theorem node_τ (d : ℕ) (g : Grid T) (ξ : ℝ) (n : ℕ) :
    instant d ξ (node d g n) = Arch.τ d g ξ n := rfl

theorem node_step (hd : 4 ≤ d) (hT : 0 < T) (hn : n < g.size) (ξ : ℝ) :
    lapse d ξ (node d g n) (root d g n ^ 2) = Arch.step d g ξ n := by
  rw [lapse,node_shift hd hT hn,node_τ,node_τ]
  rfl

#print axioms course_fixed
#print axioms node_valid
#print axioms node_step

end Hinge
end
end Landau.Sharp
