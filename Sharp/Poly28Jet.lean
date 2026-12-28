module
public import Sharp.Poly28Space
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

variable {S : Set ℝ} {F G : ℝ → Space d → ℝ}

inductive Jet {d : ℕ} (S : Set ℝ) (t : ℝ) :
    (ℝ → Space d → ℝ) → (Space d → ℝ) → Prop
  | term {c : ℝ → ℝ} {a : ℝ} {n : ℕ} {f : Space d → ℝ}
      (hc : HasDerivWithinAt c a S t) (hf : Poly n f) :
      Jet S t (fun s v => c s * f v) (fun v => a * f v)
  | add {F G : ℝ → Space d → ℝ} {f g : Space d → ℝ}
      (h : Jet S t F f) (k : Jet S t G g) :
      Jet S t (fun s v => F s v + G s v) (fun v => f v + g v)

theorem Jet.frozen (hf : Poly n f) : Jet S t (fun _ => f) (fun _ => 0) := by
  simpa using Jet.term (hasDerivWithinAt_const t S (1:ℝ)) hf

theorem Jet.const {c : ℝ → ℝ} (hc : HasDerivWithinAt c a S t) :
    Jet (d:=d) S t (fun s _ => c s) (fun _ => a) := by
  simpa using Jet.term hc (Poly.const (d:=d) 0 1)

theorem Jet.poly (h : Jet S t F f) (s : ℝ) : ∃ n, Poly n (F s) := by
  induction h with
  | @term c a n f hc hf => exact ⟨n,hf.smul (c s)⟩
  | add _ _ ha hb =>
    obtain ⟨n,hn⟩ := ha
    obtain ⟨m,hm⟩ := hb
    exact ⟨max n m,(hn.mono (le_max_left _ _)).add (hm.mono (le_max_right _ _))⟩

theorem Jet.smooth (h : Jet S t F f) (s : ℝ) : ContDiff ℝ ∞ (F s) :=
  (h.poly s).choose_spec.smooth

theorem Jet.dot (h : Jet S t F f) : ∃ n, Poly n f := by
  induction h with
  | @term c a n f hc hf => exact ⟨n,hf.smul a⟩
  | add _ _ ha hb =>
    obtain ⟨n,hn⟩ := ha
    obtain ⟨m,hm⟩ := hb
    exact ⟨max n m,(hn.mono (le_max_left _ _)).add (hm.mono (le_max_right _ _))⟩

theorem Jet.eval (h : Jet S t F f) (v : Space d) :
    HasDerivWithinAt (fun s => F s v) (f v) S t := by
  induction h with
  | term h _ => exact h.mul_const _
  | add _ _ ha hb => exact ha.add hb

theorem Jet.sum {ι : Type*} (A : Finset ι) {F : ι → ℝ → Space d → ℝ}
    {f : ι → Space d → ℝ} (h : ∀ i ∈ A, Jet S t (F i) (f i)) :
    Jet S t (fun s v => ∑ i ∈ A, F i s v) (fun v => ∑ i ∈ A, f i v) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using Jet.frozen (S:=S) (t:=t) (Poly.const (d:=d) 0 0)
  | @insert i A hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem Jet.scale {c : ℝ → ℝ} (h : Jet S t F f) (hc : HasDerivWithinAt c a S t) :
    Jet S t (fun s v => c s * F s v) (fun v => a * F t v + c t * f v) := by
  induction h with
  | @term b z n f hb hf =>
    simpa only [Pi.mul_apply,add_mul,mul_assoc] using Jet.term (hc.mul hb) hf
  | add _ _ ha hb =>
    simp only [mul_add]
    convert ha.add hb using 1
    funext v
    ring

theorem Jet.smul (q : ℝ) (h : Jet S t F f) :
    Jet S t (fun s v => q * F s v) (fun v => q * f v) := by
  simpa using h.scale (hasDerivWithinAt_const t S q)

theorem Jet.sub (h : Jet S t F f) (k : Jet S t G g) :
    Jet S t (fun s v => F s v - G s v) (fun v => f v - g v) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (k.smul (-1))

#print axioms Jet.sum
#print axioms Jet.scale

end Dual

end
end Landau.Sharp
