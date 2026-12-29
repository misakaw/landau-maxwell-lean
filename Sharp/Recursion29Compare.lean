module
public import Sharp.Recursion29Agree
public import Sharp.Recursion29Shadow
public import Sharp.Recursion29Marked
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
open Flex (Mat)
open Roll (Sign)
open Hinge (Fixed pull)
open scoped Matrix
variable {O A B : Mat d} {k i j : Fin d} {x u : Space d}
    {F : Space d → ℝ}
open March (Grid)
open Branch (Word)
open Roll (Pair)
open Hinge (course course_fixed node root)
variable {T r : ℝ} {G : ℕ → Grid T}
    {C : ∀ n, Word (G n).size (Pair d)}
    {φ i₀ : ℕ → ℕ}
variable {ξ δ : ℝ} {a : ℕ → ℝ}
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open Hinge (Coefs atStep stepSlope gain relative_mem)
open Intrinsic (entries variation initial)
variable {v : ℝ} {z : Space d} {θ : ℝ}
open Vista (hotAt coldAt)
open Hinge (direction position covariance dotPosition dotCovariance signal signalStep
    moves dotMoves shifts dotShifts heats dotHeats pushed)
variable {g : Grid T} {c : Word g.size (Pair d)} {σ : Word g.size (Sign d)}
    {D : MeshData d} {L : EdgeData d} {b : ℝ} {n i₁ : ℕ}

/-- Every augmented moment matches at the zero endpoint. No restriction
on either convergence rate or on the deterministic cold words. -/
theorem compare (hd : 4 ≤ d) (hT : 0 < T)
    (hδ : δ ∈ Icc (0:ℝ) (scale T)) (hg : March.Fine G)
    (ha : Tendsto a atTop (𝓝 0)) (k : Fin d)
    (C : ∀ n, Word (G n).size (Pair d)) (x : Space d) (n : ℕ) :
    Tendsto (fun m => moments n (marked k (G m) (C m) x δ (a m)) (G m).size -
      moments n (model k (G m) (C m) x δ) (G m).size) atTop (𝓝 0) := by
  have hm := agree hd hT hδ hg ha k C x (hotAt δ T k x)
  have hp := marked_paths hd hT k C x δ a
  have hq := model_paths hd hT k C x δ
  refine hm.moments (Intrinsic.fine hd hT hg) (n:=n)
    (X:=fun m => moments n (marked k (G m) (C m) x δ (a m)))
    (Y:=fun m => moments n (model k (G m) (C m) x δ))
    (z:=atWord n (beginAt (coldAt δ T k x))) ?_ ?_ ?_
  · exact Eventually.of_forall fun m => (hp m).propagation
      (fun _ _ => left_aligned _ _ _ _ _ _ _) n
  · exact Eventually.of_forall fun m => (hq m).propagation
      (fun _ _ => front_aligned _ _ _ _ _) n
  exact Eventually.of_forall fun m => ⟨(hp m).init n,(hq m).init n⟩

theorem compare_monomial (hd : 4 ≤ d) (hT : 0 < T)
    (hδ : δ ∈ Icc (0:ℝ) (scale T)) (hg : March.Fine G)
    (ha : Tendsto a atTop (𝓝 0)) (k : Fin d)
    (C : ∀ n, Word (G n).size (Pair d)) (x : Space d) (s : Slots (Index d) n) :
    Tendsto (fun m => (𝔼 σ, atWord n (marked k (G m) (C m) x δ (a m) σ (G m).size) s) -
        𝔼 σ, atWord n (model k (G m) (C m) x δ σ (G m).size) s) atTop (𝓝 0) :=
  tendsto_pi_nhds.mp (compare hd hT hδ hg ha k C x n) s

#print axioms compare
#print axioms compare_monomial

end Recursion
end
end Landau.Sharp
