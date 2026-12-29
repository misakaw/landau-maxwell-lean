module
public import Sharp.Hinge29Path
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
open scoped BigOperators
theorem zip_average (g : Grid T) (f : Word g.size (Draw d) → ℝ) :
    (𝔼 w, f w) =
      𝔼 c : Word g.size (Pair d), 𝔼 σ : Word g.size (Sign d), f (zip d _ (c,σ)) := by
  rw [← Branch.expect_product (fun z => f (zip d g.size z))]
  exact (Fintype.expect_equiv (zip d g.size) _ f fun _ => rfl).symm

def gain (d : ℕ) (T r θ : ℝ) :=
  Real.sqrt (Intrinsic.width d (scale T))*Real.sqrt (pace d (scale T) r (θ^2))/scale T

theorem scale_valid (hT : 0 < T) : scale T ∈ Ico (0:ℝ) 1 :=
  ⟨(Rectangle.positive hT).le,sub_lt_self _ (Real.exp_pos _)⟩

theorem gain_exact (hd : 4 ≤ d) (hT : 0 < T) (hn : n < g.size) :
    root d g n * gain d T (node d g n) (root d g n) = hotAngle (g.dt n) / scale T := by
  have he := angle_eq hd (node_valid hd hT hn (scale_valid hT))
    (Real.sqrt_nonneg _)
  rw [node_step hd hT hn,Arch.step_self hd hT] at he
  rw [gain,← mul_div_assoc,← mul_assoc]
  exact congrArg (· / scale T) he

theorem sample_eq (ho : Fixed k O) (σ : Sign d) (x : Space d) :
    pull k O σ ⬝ᵥ (Oᵀ *ᵥ x) = Roll.sample k x σ :=
  ho.rev.dot _ _

def signalStep (k : Fin d) (x : Space d) (g : Grid T)
    (c : Word g.size (Pair d)) (σ : Word g.size (Sign d)) (n : ℕ) :=
  root d g n * gain d T (node d g n) (root d g n) *
    (direction k g c σ n ⬝ᵥ ((course k g c (n+1))ᵀ *ᵥ x))

def signal (k : Fin d) (x : Space d) (g : Grid T)
    (c : Word g.size (Pair d)) (σ : Word g.size (Sign d)) (n : ℕ) :=
  ∑ i ∈ Finset.range n, signalStep k x g c σ i

theorem signal_step (hd : 4 ≤ d) (hT : 0 < T) (hn : n < g.size)
    (k : Fin d) (x : Space d) (c : Word g.size (Pair d)) (σ : Word g.size (Sign d)) :
    signalStep k x g c σ n = Roll.stepSignal k x (g.dt n) (σ ⟨n,hn⟩) / scale T := by
  rw [signalStep,gain_exact hd hT hn,direction,dite_eq_left hn,
    sample_eq (course_fixed _ _ _ _),Roll.stepSignal,div_mul_eq_mul_div]

theorem signal_eq (hd : 4 ≤ d) (hT : 0 < T) (m : Mesh d T) (k : Fin d) (x : Space d)
    (c : Word m.grid.size (Pair d)) (σ : Word m.grid.size (Sign d)) (hn : n ≤ m.grid.size) :
    (m.path k x (zip d _ (c,σ)) n).2 / scale T = signal k x m.grid c σ n := by
  induction n with
  | zero => simp [Mesh.path,Branch.run,Branch.beginAt,signal]
  | succ i ih =>
    have hi : i < m.grid.size := hn
    have hs := ih hi.le
    rw [Mesh.path,Branch.succ _ _ _ hi]
    change ((m.path k x (zip d _ (c,σ)) i).2 +
      Roll.stepSignal k x (m.grid.dt i) (σ ⟨i,hi⟩))/scale T = _
    rw [add_div,hs,signal,signal,Finset.sum_range_succ,signal_step hd hT hi]

#print axioms zip_average
#print axioms signal_eq

end Hinge
end
end Landau.Sharp
