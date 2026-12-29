module
public import Sharp.Orientation29Plane
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Orientation
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open Roll (Sign Pair cold blade turn coldAngle)
open March (Grid)
open BeamModel (beta)
open Branch (Word)
open Hinge (course course_fixed Fixed)
open Flex (Mat)
open scoped BigOperators Matrix
variable {T h t α : ℝ} {k i j : Fin d} {x u z : Space d}
    {g : Grid T} {n : ℕ} {G : ℕ → Grid T}

theorem sum_entry (k : Fin d) (v : Space d) :
    (∑ i, ∑ j, entry k v i j) = -2*((d:ℝ)-2)*(∑ i, v i) := by
  have hh (i : Fin d) :
      (∑ j, entry k v i j) =
        -(d:ℝ)*v i - (∑ j, v j) + 3*v i + (if i=k then ∑ j, v j else 0) := by
    have he : (∑ j, if i=k then v j else 0) = if i=k then ∑ j, v j else 0 := by
      by_cases h : i=k <;> simp [h]
    simp only [entry,Finset.sum_add_distrib,Finset.sum_sub_distrib,he]
    simp
    ring
  simp only [hh,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp
  ring

theorem double_square (x z : Space d) :
    (∑ i, ∑ j, (x i * z j - x j * z i)^2) =
      2*((x ⬝ᵥ x)*(z ⬝ᵥ z)-(x ⬝ᵥ z)^2) := by
  have he (i j : Fin d) : (x i*z j-x j*z i)^2 =
      (x i*x i)*(z j*z j) - 2*(x i*z i)*(x j*z j) + (z i*z i)*(x j*x j) := by ring
  simp only [he,dotProduct,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_mul]
  ring

theorem second_avg (hx : x k = 0) (z : Space d) :
    (𝔼 p, second k x z p) = -2*((d:ℝ)-2)*(x ⬝ᵥ z) / d / d := by
  rw [Branch.expect_product]
  simp only [second_eq hx,Fintype.expect_eq_sum_div_card,Fintype.card_fin,← Finset.sum_div]
  exact congrArg (fun a : ℝ => a / d / d) (sum_entry k (fun i => x i*z i))

theorem square_avg (hx : x k = 0) (hz : z k = 0) :
    (𝔼 p, (cross k x z p)^2) = 2*((x ⬝ᵥ x)*(z ⬝ᵥ z)-(x ⬝ᵥ z)^2) / d / d := by
  rw [Branch.expect_product]
  simp only [cross_eq hx hz,Fintype.expect_eq_sum_div_card,Fintype.card_fin,
    ← Finset.sum_div,double_square]

theorem zero_odd {F : Pair d → ℝ} (h : ∀ p, F p.swap = -F p) :
    (𝔼 p, F p) = 0 := by
  have he := Fintype.expect_equiv (Equiv.prodComm (Fin d) (Fin d))
    (fun p => -F p) F (fun p => (h p).symm)
  rw [Finset.expect_neg_distrib] at he
  linarith only [he]

theorem cross_avg (k : Fin d) (x z : Space d) :
    (𝔼 p, cross k x z p) = 0 :=
  zero_odd fun p => (swapped k x z p).1

theorem mixed_avg (k : Fin d) (x z : Space d) :
    (𝔼 p, cross k x z p * second k x z p) = 0 := by
  apply zero_odd
  intro p
  rw [(swapped k x z p).1,(swapped k x z p).2,neg_mul]

#print axioms cross_avg
#print axioms mixed_avg
#print axioms square_avg
#print axioms second_avg

end Orientation
end
end Landau.Sharp
