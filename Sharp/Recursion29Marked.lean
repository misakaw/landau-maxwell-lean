module
public import Sharp.Recursion29Stage
public import Sharp.Recursion29Zero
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

def marked (k : Fin d) (g : Grid T) (c : Word g.size (Pair d))
    (x : Space d) (δ ξ : ℝ) (σ : Word g.size (Sign d)) (i : ℕ) : State d :=
  pack 1 (signal k x g c σ i) (position k g c σ x δ ξ i) 0
    (covariance k g c σ δ ξ i) 0

theorem step_without_slope (k : Fin d) (b h θ : ℝ) (w : Coefs) (z u x : Space d)
    (A : Mat d) :
    update k b w 0 θ z u (pack 1 h x 0 A 0) =
      pack 1 (h+θ*(u ⬝ᵥ z))
        (Hinge.motion k u w θ *ᵥ x + Hinge.shift k u w θ b) 0
        (Hinge.carry (Hinge.motion k u w θ) A + Hinge.deposit k w θ) 0 := by
  have ht : Hinge.tangent k u w 0 θ = 0 := by
    simp [tangent_split,deltaDot,Pdot,Qdot,swing,bend,Hinge.diag_combo]
  have hd : Hinge.deposit k 0 θ = 0 := by
    simp [deposit_split,source,Hinge.diag_combo]
  have hs : Hinge.shift k u 0 θ b = 0 := by simp [Hinge.shift]
  rw [update_pack]
  simp [advance,ht,hd,hs,pushed]

def mark (k : Fin d) (g : Grid T) (c : Word g.size (Pair d)) (x : Space d) (i : ℕ) :=
  gain d T (node d g i) (root d g i) • ((course k g c (i+1))ᵀ *ᵥ x)

theorem signal_succ (k : Fin d) (g : Grid T) (c : Word g.size (Pair d))
    (x : Space d) (σ : Word g.size (Sign d)) (i : ℕ) :
    signal k x g c σ (i+1) = signal k x g c σ i +
      root d g i * (direction k g c σ i ⬝ᵥ mark k g c x i) := by
  rw [Hinge.signal,Hinge.signal,Finset.sum_range_succ,signalStep,mark,dotProduct_smul,smul_eq_mul,mul_assoc]

theorem marked_advance (k : Fin d) (g : Grid T) (c : Word g.size (Pair d))
    (x : Space d) (δ ξ : ℝ) (σ : Word g.size (Sign d)) (i : ℕ) :
    marked k g c x δ ξ σ (i+1) =
      update k (hotAt δ T k x) (atStep d g δ ξ i) 0 (root d g i)
        (mark k g c x i) (direction k g c σ i) (marked k g c x δ ξ σ i) := by
  rw [marked,marked,step_without_slope,signal_succ]
  rfl

theorem marked_paths (hd : 4 ≤ d) (hT : 0 < T) (k : Fin d)
    (C : ∀ n, Word (G n).size (Pair d)) (x : Space d) (δ : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    Paths (Intrinsic.grid hd hT (G n))
      (left k G C (hotAt δ T k x) (endpoint k G C x δ a) n)
      (right k G C (hotAt δ T k x) (endpoint k G C x δ a) n)
      (marked k (G n) (C n) x δ (a n)) (beginAt (coldAt δ T k x)) := by
  constructor
  · intro σ
    simp only [marked,Hinge.signal,Finset.range_zero,Finset.sum_empty]
    rfl
  intro i hi σ
  exact (marked_advance k (G n) (C n) x δ (a n) σ i).trans
    (stage_move hd hT C k (hotAt δ T k x) (D:=endpoint k G C x δ a) (n:=n) hi rfl σ
      (marked k (G n) (C n) x δ (a n) σ i)).symm

#print axioms marked_paths

end Recursion
end
end Landau.Sharp
