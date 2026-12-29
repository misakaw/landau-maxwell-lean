module
public import Sharp.Moment29Regular
public import Sharp.Recursion29Shadow
public import Sharp.Seed29Wick
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Moment
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Recursion (Index State mean cov)
open March (Readout)
open Seed (Wick)
open Flex (Mat)
open scoped Matrix BigOperators
variable {n m : ℕ} {f g : Space d → ℝ} {U : Readout d}
    {A B Q : Mat d} {Y x : Space d} {i j k : Fin d}

abbrev Statistic (d : ℕ) := Space d → Mat d → ℝ

/-- A polynomial in the mean and covariance with the indicated
Gaussian expectation. The evaluation identities also allow atoms. -/
structure Represents (F : Statistic d) (f : Space d → ℝ) : Prop where
  regular : Regular 0 (fun _ X => F (mean X) (cov X))
  value : ∀ ⦃U : Readout d⦄ ⦃Y : Space d⦄ ⦃Q : Mat d⦄, Wick U Y Q → F Y Q = U.eval f

variable {F G : Statistic d} {H : Fin d → Statistic d}

theorem Represents.const (c : ℝ) : Represents (d:=d) (fun _ _ => c) (fun _ => c) :=
  ⟨Regular.const 0 c,fun _ _ _ hw => (hw.const c).symm⟩

theorem Represents.add (h : Represents F f) (h' : Represents G g) (hf : Poly n f) (hg : Poly n g) :
    Represents (fun Y Q => F Y Q + G Y Q) (fun x => f x + g x) := by
  refine ⟨h.regular.plus h'.regular,?_⟩
  intro U Y Q hw
  rw [U.add hf hg,h.value hw,h'.value hw]

theorem Represents.mul (h : Represents F f) (hf : Poly n f) (a : ℝ) :
    Represents (fun Y Q => a * F Y Q) (fun x => a * f x) := by
  refine ⟨(Regular.const 0 a).mul h.regular,?_⟩
  intro U Y Q hw
  rw [U.mul hf a,h.value hw]

theorem Represents.coord (h : Represents F f) (hf : Poly n f)
    (hH : ∀ j, Represents (H j) (D j f)) (i : Fin d) :
    Represents (fun Y Q => Y i * F Y Q + ∑ j, Q i j * H j Y Q) (fun x => x i * f x) := by
  refine ⟨?_,?_⟩
  · exact ((Regular.coord 0 (Index.pos i)).mul h.regular).plus
      (Regular.sum (F:=fun j _ X => cov X i j * H j (mean X) (cov X)) _
        (fun j => (Regular.coord 0 (Index.cov i j)).mul (hH j).regular))
  intro U Y Q hw
  rw [hw.coord hf,h.value hw]
  exact congrArg (Y i*U.eval f+·) (Finset.sum_congr rfl fun j _ =>
    congrArg (Q i j * ·) ((hH j).value hw))

theorem exists_rep (hf : Poly n f) : ∃ F, Represents F f := by
  suffices ∀ (N l : ℕ) (p : Space d → ℝ), l < N → Poly l p → ∃ F, Represents F p from
    this (n+1) n f (Nat.lt_succ_self _) hf
  intro N
  induction N with
  | zero => intro l p hl; omega
  | succ N ih =>
    intro l p hl hp
    induction hp with
    | const l c => exact ⟨_,Represents.const c⟩
    | @add l f g hf hg if' ig =>
      obtain ⟨F,hF⟩ := if' hl
      obtain ⟨G,hG⟩ := ig hl
      exact ⟨_,hF.add hG hf hg⟩
    | @smul a l f hf hi =>
      obtain ⟨F,hF⟩ := hi hl
      exact ⟨_,hF.mul hf a⟩
    | step _ hi => exact hi (by omega)
    | @coord i l f hf _ =>
      have hm : l < N := by omega
      obtain ⟨F,hF⟩ := ih _ _ hm hf
      choose H hH using fun j => ih _ _ hm (hf.dx j)
      exact ⟨_,hF.coord hf hH i⟩

theorem Represents.signed (h : Represents F f) :
    Regular 0 (fun _ X => X Index.signal * F (mean X) (cov X)) :=
  (Regular.coord 0 Index.signal).mul h.regular

#print axioms exists_rep
#print axioms Represents.signed

end Moment
end
end Landau.Sharp
