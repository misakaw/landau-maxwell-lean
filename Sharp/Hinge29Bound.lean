module
public import Sharp.Hinge29Price
public import Sharp.Hinge29Signal
public import Sharp.Keel29Corners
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
open Vista (hotAt coldAt normFactor)
open Flex (HasMatDerivAt HasPointDerivAt)
open scoped BigOperators
open Keel (vertex skeleton)
variable {D : Space d} {v : ℝ} {G : ℕ → Grid T}
def price (k : Fin d) (T δ ξ a b : ℝ) (D : Space d)
    (X U : Fin d → Space d) (C B : Mat d) :=
  let K := precision k T δ ξ C
  let R := corrected k a b C B
  (∑ i, D i * Keel.sq K (adjusted k a b (X i) (U i))) + Matrix.trace (R*K*R*K)/2

def cost (k : Fin d) (g : Grid T) (δ ξ a b : ℝ) (D : Space d)
    (c : Word g.size (Pair d)) (σ : Word g.size (Sign d)) :=
  price k T δ ξ a b D
    (fun i => position k g c σ (Keel.unit i) δ ξ g.size)
    (fun i => dotPosition k g c σ (Keel.unit i) δ ξ g.size)
    (covariance k g c σ δ ξ g.size) (dotCovariance k g c σ δ ξ g.size)

def average (k : Fin d) (g : Grid T) (δ ξ a b : ℝ) (D : Space d)
    (c : Word g.size (Pair d)) := 𝔼 σ, cost k g δ ξ a b D c σ

theorem cost_eq (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc (0:ℝ) (scale T))
    (hξ : ξ ∈ Ioo (0:ℝ) 1) (m : Mesh d T) (k : Fin d) (a b : ℝ) (D : Space d)
    (c : Word m.grid.size (Pair d)) (σ : Word m.grid.size (Sign d)) :
    let w := zip d _ (c,σ)
    Keel.averaged m k w δ ξ (split k a b) D (Keel.kernel m k δ ξ w) =
      cost k m.grid δ ξ a b D c σ := by
  have ho := course_fixed k m.grid c m.grid.size
  dsimp only
  simp only [Keel.averaged,kernel_eq hd hT hδ hξ,residual_eq hd hT hδ hξ,
    velocity_eq hd hT hδ hξ,ho.cost,ho.price]
  rfl

/-- The final orientation has disappeared, including in the quadratic
covariance term. The original prior is retained exactly. -/
theorem bound_eq (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc (0:ℝ) (scale T))
    (hξ : ξ ∈ Ioo (0:ℝ) 1) (k : Fin d) (g : Grid T) (a b : ℝ) (D : Space d) :
    Keel.bound k g δ ξ (split k a b) D =
      𝔼 c, average k g δ ξ a b D c := by
  refine (zip_average g (fun w => Keel.averaged (skeleton d g) k w δ ξ (split k a b) D
    (Keel.kernel (skeleton d g) k δ ξ w))).trans ?_
  refine Finset.expect_congr rfl fun c _ => Finset.expect_congr rfl fun σ _ => ?_
  exact cost_eq hd hT hδ hξ (skeleton d g) k a b D c σ

theorem vertex_sum (k i : Fin d) (hi : i ≠ k) (δ : ℝ) (x : Fin d → ℝ) :
    (∑ j, vertex k δ i j * x j) =
      ((d:ℝ)-order d*δ)*x k + (order d*δ)*x i := by
  have he (j : Fin d) : vertex k δ i j * x j =
      (if j=k then ((d:ℝ)-order d*δ)*x k else 0) +
      (if j=i then (order d*δ)*x i else 0) := by
    by_cases hj : j=k
    · simp [vertex,hj,Ne.symm hi]
    by_cases h : j=i
    · simp [vertex,h,hi]
    simp [vertex,hj,h]
  simp [he,Finset.sum_add_distrib]

#print axioms cost_eq
#print axioms bound_eq
#print axioms vertex_sum

end Hinge
end
end Landau.Sharp
