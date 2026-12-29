module
public import Sharp.Hinge29Heat
public import Sharp.Hinge29Course
public import Sharp.Arch29Label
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
open Arch (time amount)
variable {c₀ : Word g.size (Pair d)} {σ : Word g.size (Sign d)}
def atStep (d : ℕ) (g : Grid T) (δ ξ : ℝ) (n : ℕ) :=
  entries d (δ/scale T) ξ (node d g n) (root d g n)

def bases (k : Fin d) (g : Grid T) (c : Word g.size (Pair d)) (δ ξ : ℝ) (n : ℕ) :=
  toRaw k (δ/scale T) ξ (time ξ) (node d g n) (course k g c n)

def direction (k : Fin d) (g : Grid T) (c : Word g.size (Pair d))
    (σ : Word g.size (Sign d)) (n : ℕ) :=
  if hn : n < g.size then pull k (course k g c (n+1)) (σ ⟨n,hn⟩) else 0

def moves (k : Fin d) (g : Grid T) (c : Word g.size (Pair d))
    (σ : Word g.size (Sign d)) (δ ξ : ℝ) (n : ℕ) :=
  motion k (direction k g c σ n) (atStep d g δ ξ n) (root d g n)

def heats (k : Fin d) (g : Grid T) (δ ξ : ℝ) (n : ℕ) :=
  deposit k (atStep d g δ ξ n) (root d g n)

theorem direction_cold (k : Fin d) (g : Grid T) (c : Word g.size (Pair d))
    (σ : Word g.size (Sign d)) (n : ℕ) :
    direction k g c σ n k = 0 := by
  unfold direction
  split
  · exact pull_zero (course_fixed _ _ _ _) _
  rfl

theorem conjugate (hd : 4 ≤ d) (ha : Valid ξ r (θ^2)) (ho : Fixed k (A*O))
    (hu : u k = 0) (hn : u ⬝ᵥ u = 1) (l t : ℝ) :
    (turn (blade (e k) u) (angle d ξ r θ) * A) * toRaw k l ξ t r O =
      toRaw k l ξ t (r+θ^2) (A*O) *
        motion k ((A*O)ᵀ *ᵥ u) (entries d l ξ r θ) θ := by
  have he : Real.exp (-(t-instant d ξ r)) =
      Real.exp (-(t-instant d ξ (r+θ^2))) * Real.exp (-lapse d ξ r (θ^2)) := by
    rw [← Real.exp_add,lapse]
    congr 1
    ring
  rw [toRaw,toRaw,Matrix.mul_smul,Matrix.smul_mul,he,← smul_smul,mul_assoc,
    ← mul_assoc A,motion_frame hd ha ho hu hn]

theorem relative_mem (hT : 0 < T) (hδ : δ ∈ Icc (0:ℝ) (scale T)) :
    δ/scale T ∈ Icc (0:ℝ) 1 := by
  have hp := Rectangle.positive hT
  exact ⟨div_nonneg hδ.1 hp.le,(div_le_one hp).mpr hδ.2⟩

theorem motion_step (hd : 4 ≤ d) (hT : 0 < T) (hξ : ξ ∈ Ico (0:ℝ) 1)
    (hn : n < m.grid.size) (k : Fin d) (c : Word m.grid.size (Pair d))
    (σ : Word m.grid.size (Sign d)) (δ : ℝ) :
    Arch.turns m k (zip d _ (c,σ)) ξ n * bases k m.grid c δ ξ n =
      bases k m.grid c δ ξ (n+1) * moves k m.grid c σ δ ξ n := by
  have ha := node_valid hd hT hn hξ
  have he : hotAngle (Arch.step d m.grid ξ n) = angle d ξ (node d m.grid n)
      (root d m.grid n) := by
    rw [angle_eq hd ha (Real.sqrt_nonneg _),node_step hd hT hn]
    rfl
  have hf := course_fixed k m.grid c (n+1)
  have hh := conjugate (A:=coldStep k m.grid c n) (O:=course k m.grid c n)
    (u:=unit k (σ ⟨n,hn⟩)) hd ha hf (by simp [unit])
    (Roll.unit_length (by omega) _ _) (δ/scale T) (time ξ)
  rw [node_shift hd hT hn] at hh
  rw [Arch.turns,dite_eq_left hn,Arch.rotate,he,moves,direction,dite_eq_left hn]
  have hs : course k m.grid c (n+1) = coldStep k m.grid c n * course k m.grid c n := rfl
  rw [bases,bases,hs,pull,atStep]
  have hc : coldStep k m.grid c n =
      turn (cold k (c ⟨n,hn⟩).1 (c ⟨n,hn⟩).2) (coldAngle d (m.grid.dt n)) := by
    rw [coldStep,dite_eq_left hn]
  rw [hc] at hh ⊢
  exact hh

#print axioms conjugate
#print axioms motion_step

end Hinge
end
end Landau.Sharp
