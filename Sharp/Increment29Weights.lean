module
public import Sharp.Increment29Channels
public import Sharp.Quadrature29Covariance
public import Sharp.Recursion29Word
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Increment
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open Flex (Mat)
open BeamModel (beta)
open Loom (Row Table Slots atWord applyTo)
open Recursion (Linear basis)
open scoped Matrix BigOperators
variable {k i j : Fin d} {n m : ℕ} {r l b h θ : ℝ}
    {x u z : Space d} {Ω Λ : Type} [Fintype Ω] [Fintype Λ]
open Quadrature (Node weight)
open Roll (Sign)
variable {w : Ω → ℝ} {G : Ω → Noise d} {g : Grid (1:ℝ)}

abbrev Sample (d n : ℕ) := Sign d × Node d n

def mass (d n : ℕ) (a : Sample d n) := Recursion.uniform (Sign d) a.1 * weight d n a.2

def signs (k : Fin d) (n : ℕ) (a : Sample d n) : Noise d :=
  pair (Roll.unit k a.1) a.2.val

theorem sign_formula (n : ℕ) (F : Sign d → Node d n → ℝ) :
    (∑ a : Sample d n, mass d n a * F a.1 a.2) =
      𝔼 σ, ∑ v, weight d n v * F σ v := by
  rw [Fintype.sum_prod_type,← Recursion.uniform_formula]
  simp only [mass,mul_assoc,Finset.mul_sum]

theorem sign_total (d n : ℕ) : ∑ a, mass d n a = 1 := by
  simpa only [mul_one,Quadrature.mass,Fintype.expect_const] using
    sign_formula (d:=d) n (fun _ _ => 1)

theorem sign_zero (k i : Fin d) : (𝔼 σ, Roll.unit k σ i) = 0 := by
  simpa only [Hinge.pull,Matrix.transpose_one,Matrix.one_mulVec] using Hinge.centered k 1 i

theorem sign_centered (k : Fin d) (n : ℕ) (i : Channel d) :
    (∑ a, mass d n a * signs k n a i) = 0 := by
  rw [sign_formula n (fun σ v => signs k n (σ,v) i)]
  cases i with
  | inl i =>
    simp only [signs,pair,Sum.elim_inl,← Finset.sum_mul,Quadrature.mass,one_mul,sign_zero]
  | inr i =>
    simp only [signs,pair,Sum.elim_inr,Quadrature.centered,Fintype.expect_const]

theorem sign_cross (k i j : Fin d) (n : ℕ) :
    (∑ a, mass d n a * (signs k n a (.inl i) * signs k n a (.inr j))) = 0 := by
  simp only [signs,pair,Sum.elim_inl,Sum.elim_inr]
  rw [sign_formula n (fun σ v => Roll.unit k σ i * v.val j)]
  simp only [mul_left_comm (weight d n _) (Roll.unit k _ i),← Finset.mul_sum,
    Quadrature.centered,mul_zero,Fintype.expect_const]

theorem balanced_signs (hd : 2 ≤ d) (k : Fin d) (n : ℕ) :
    Balanced k (mass d n) (signs k n) := by
  refine ⟨sign_total d n,sign_centered k n,?_⟩
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [signs,pair,Sum.elim_inl]
      rw [sign_formula n (fun σ _ => Roll.unit k σ i*Roll.unit k σ j)]
      simp only [← Finset.sum_mul,Quadrature.mass,one_mul]
      simpa only [Hinge.pull,Matrix.transpose_one,Matrix.one_mulVec,gram,beta] using
        Hinge.pull_pair hd (Hinge.Fixed.one k) i j
    | inr j => exact sign_cross k i j n
  | inr i =>
    cases j with
    | inl j =>
      simp only [mul_comm (signs k n _ (.inr i)) (signs k n _ (.inl j))]
      exact sign_cross k j i n
    | inr j =>
      simp only [signs,pair,Sum.elim_inr]
      rw [sign_formula n (fun _ v => v.val i*v.val j)]
      simp only [Quadrature.isotropic,Fintype.expect_const,gram]

#print axioms balanced_signs

end Increment
end
end Landau.Sharp
