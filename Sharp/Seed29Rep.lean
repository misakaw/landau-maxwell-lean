module
public import Sharp.Seed29Lift
public import Sharp.Seed29Expand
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
variable {F : Point d → ℝ} {H : Fin d → Point d → ℝ}

theorem Represents.coord (h : Represents F f) (hf : Poly n f)
    (hH : ∀ j, Represents (H j) (D j f)) (i : Fin d) :
    Represents (fun x => x.1 i*F x + ∑ j, x.2 i j*H j x) (fun v => v i*f v) := by
  refine ⟨?_,?_,?_⟩
  · refine ContDiff.add (ContDiff.mul (by fun_prop) h.smooth)
      (ContDiff.sum fun j _ => ContDiff.mul (by fun_prop) (hH j).smooth)
  · intro U Y Q hw
    rw [hw.coord hf,h.value hw]
    exact congrArg (Y i*U.eval f+·) (Finset.sum_congr rfl fun j _ =>
      congrArg (Q i j * ·) ((hH j).value hw))
  intro U y q A a t hw he
  have hb (j : Fin d) :
      HasDerivAt (fun s => q s i j*H j (point (y s) (q s)))
        (flowQ A a (q t) i j * U.eval (D j f) + q t i j*U.eval (gen A a (D j f))) t := by
    rw [← (hH j).value hw]
    exact (he.cov i j).mul ((hH j).derivative hw he)
  have ha := (he.mean i).mul (h.derivative hw he)
  rw [h.value hw] at ha
  rw [hw.gen_derivative A a hf]
  exact ha.add (HasDerivAt.fun_sum fun j _ => hb j)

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

#print axioms exists_rep

end Seed
end
end Landau.Sharp
