module
public import Sharp.March29Readout
public import Sharp.Flex29Data
public import Sharp.Poly28Spin
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Seed
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open March (Readout)
open Flex (Mat)
open scoped Matrix
variable {n m : ℕ} {f g : Space d → ℝ} {U : Readout d}
    {A B Q : Mat d} {Y a : Space d} {i j k : Fin d}

/-- Algebraic Gaussian integration by parts on polynomials. This also
holds for point masses, with zero covariance. -/
structure Wick (U : Readout d) (Y : Space d) (Q : Mat d) : Prop where
  const : ∀ c, U.eval (fun _ => c) = c
  coord : ∀ ⦃n f⦄, Poly (d:=d) n f → ∀ i,
    U.eval (fun x => x i*f x) = Y i*U.eval f + ∑ j, Q i j * U.eval (D j f)

def atom (Y : Space d) : Readout d where
  eval f := f Y
  add := by intros; rfl
  mul := by intros; rfl

theorem atom_wick (Y : Space d) : Wick (atom Y) Y 0 := by
  refine ⟨fun _ => rfl,?_⟩
  intro n f _ i
  simp [atom]

theorem lin_add (U : Readout d) (hf : Poly n f) (hg : Poly m g) :
    U.eval (fun x => f x + g x) = U.eval f + U.eval g :=
  U.add (hf.mono (le_max_left _ _)) (hg.mono (le_max_right _ _))

theorem lin_sub (U : Readout d) (hf : Poly n f) (hg : Poly m g) :
    U.eval (fun x => f x - g x) = U.eval f - U.eval g := by
  simpa only [neg_one_mul,sub_eq_add_neg] using
    (lin_add U hf (hg.smul (-1))).trans
      (congrArg (U.eval f + ·) (U.mul hg (-1)))

theorem lin_sum (U : Readout d) {α : Type*} (s : Finset α)
    {F : α → Space d → ℝ} (h : ∀ i ∈ s, Poly n (F i)) :
    U.eval (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, U.eval (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [U.zero]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, Poly n (F i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [U.add (h a (Finset.mem_insert_self _ _)) (Poly.sum _ hs),ih hs]

theorem lin_comb (U : Readout d) {α : Type*} [Fintype α]
    (z : α → ℝ) {F : α → Space d → ℝ} (h : ∀ i, Poly n (F i)) :
    U.eval (fun x => ∑ i, z i * F i x) = ∑ i, z i * U.eval (F i) := by
  rw [lin_sum U _ (F := fun i x => z i * F i x) (fun i _ => (h i).smul _)]
  exact Finset.sum_congr rfl fun i _ => U.mul (h i) _

#print axioms atom_wick
#print axioms lin_comb

end Seed
end
end Landau.Sharp
