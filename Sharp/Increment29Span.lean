module
public import Sharp.Increment29Slot
public import Sharp.Moment29Read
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
    {x u z : Space d}
open Moment (monomial monomial_append)
variable {f g : State d → ℝ} {p : Space d → ℝ} {a : Slots (Slot d) n}

/-- The ordinary linear span of the ordered products, allowing all degrees. -/
inductive Test : (State d → ℝ) → Prop
  | word {n : ℕ} (a : Slots (Slot d) n) : Test (monomial a)
  | plus {f g : State d → ℝ} : Test f → Test g → Test (fun X => f X+g X)
  | left {f : State d → ℝ} (c : ℝ) : Test f → Test (fun X => c*f X)

theorem Test.const (c : ℝ) : Test (d:=d) (fun _ => c) := by
  simpa only [monomial,atWord,Finset.univ_eq_empty,Finset.prod_empty,mul_one] using
    (Test.word (d:=d) (n:=0) Fin.elim0).left c

theorem Test.coord (i : Slot d) : Test (fun X => X i) := by
  have he : (fun X : State d => X i) = monomial (n:=1) (fun _ => i) := by
    funext X
    simp [monomial,atWord]
  rw [he]
  exact Test.word _

theorem Test.mul (hf : Test f) (hg : Test g) : Test (fun X => f X*g X) := by
  induction hf with
  | plus _ _ hi hj => simpa only [add_mul] using hi.plus hj
  | left c _ hi => simpa only [mul_assoc] using hi.left c
  | word a =>
    induction hg with
    | plus _ _ hi hj => simpa only [mul_add] using hi.plus hj
    | left c _ hi => simpa only [mul_left_comm c] using hi.left c
    | word b =>
      simp only [monomial_append]
      exact Test.word _

theorem Test.total {ι : Type*} [Fintype ι] {F : ι → State d → ℝ}
    (h : ∀ i, Test (F i)) : Test (fun X => ∑ i, F i X) := by
  classical
  suffices ∀ s : Finset ι, Test (fun X => ∑ i ∈ s, F i X) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Test.const _
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).plus ih

theorem Test.view_test (hp : Poly n p) : Test (fun X => p (view X)) := by
  induction hp with
  | const _ c => exact Test.const c
  | add _ _ hi hj => exact hi.plus hj
  | smul c _ hi => exact hi.left c
  | step _ hi => exact hi
  | coord i _ hi => exact (Test.coord (some (some i))).mul hi

theorem Test.weighted (hp : Poly n p) :
    Test (fun X => X (some none)*p (view X)) :=
  (Test.coord (some none)).mul (Test.view_test hp)

theorem Test.cont (hf : Test f) : Continuous f := by
  induction hf with
  | word a => unfold monomial atWord;fun_prop
  | plus _ _ hi hj => exact hi.add hj
  | left c _ hi => exact continuous_const.mul hi

theorem Test.poly (hf : Test f) : ∃ n, ∀ s, Poly n (fun y => f (pack 1 s y)) := by
  induction hf with
  | @word n a => exact ⟨n,word_poly a⟩
  | plus _ _ hi hj =>
    obtain ⟨n,hn⟩ := hi
    obtain ⟨m,hm⟩ := hj
    exact ⟨max n m,fun s =>
      ((hn s).mono (le_max_left _ _)).add ((hm s).mono (le_max_right _ _))⟩
  | left c _ hi =>
    obtain ⟨n,hn⟩ := hi
    exact ⟨n,fun s => (hn s).smul c⟩

#print axioms Test.weighted
#print axioms Test.poly

end Increment
end
end Landau.Sharp
