module
public import Sharp.Hinge29Course
public import Sharp.Hinge29Block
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
theorem pull_dot (k : Fin d) (O : Mat d) (σ : Sign d) (x : Space d) :
    pull k O σ ⬝ᵥ x = Roll.sample k (O *ᵥ x) σ := by
  rw [pull,Matrix.mulVec_transpose,← Matrix.dotProduct_mulVec]
  rfl

theorem pull_apply (k : Fin d) (O : Mat d) (σ : Sign d) (i : Fin d) :
    pull k O σ i = Roll.sample k (O *ᵥ e i) σ := by
  rw [← pull_dot,dotProduct_comm,Roll.basis_dot]

theorem centered (k : Fin d) (O : Mat d) (i : Fin d) :
    (𝔼 σ, pull k O σ i) = 0 := by
  simp only [pull_apply]
  exact Roll.sample_centered k _

theorem restricted_dot (x z : Space d) (k : Fin d) :
    (∑ i, if i=k then 0 else x i*z i) = x ⬝ᵥ z - x k*z k := by
  have he (i : Fin d) : (if i=k then 0 else x i*z i) =
      x i*z i - (if i=k then x i*z i else 0) := by
    by_cases hi : i=k <;> simp [hi]
  simp [he,dotProduct,Finset.sum_sub_distrib]

theorem pull_average (hd : 2 ≤ d) (ho : Fixed k O) (x z : Space d) :
    (𝔼 σ, (pull k O σ ⬝ᵥ x)*(pull k O σ ⬝ᵥ z)) =
      1/order d*(x ⬝ᵥ z-x k*z k) := by
  simp only [pull_dot]
  rw [Roll.sample_cross hd,restricted_dot,ho.dot,ho.coord,ho.coord]

theorem pull_pair (hd : 2 ≤ d) (ho : Fixed k O) (i j : Fin d) :
    (𝔼 σ, pull k O σ i * pull k O σ j) =
      if i=j then split k 0 (1/order d) i else 0 := by
  have he (z : Space d) (i : Fin d) : z ⬝ᵥ e i = z i := by
    rw [dotProduct_comm,Roll.basis_dot]
  have hm := pull_average hd ho (e i) (e j)
  simp only [he] at hm
  rw [hm]
  by_cases hi : i=k
  · subst i
    by_cases hj : j=k
    · simp [e,split,hj]
    simp [e,hj,Ne.symm hj]
  by_cases hij : i=j
  · subst j
    simp [e,split,hi]
  simp [e,hi,hij]

theorem squareLaw (hd : 2 ≤ d) (ho : Fixed k O) (i j : Fin d) :
    (𝔼 σ, pull k O σ i * pull k O σ j) =
      𝔼 σ, unit k σ i * unit k σ j := by
  have he := pull_pair hd (Fixed.one k) i j
  rw [pull_pair hd ho]
  simpa only [pull,Matrix.transpose_one,Matrix.one_mulVec] using he.symm

#print axioms centered
#print axioms pull_pair
#print axioms squareLaw

end Hinge
end
end Landau.Sharp
