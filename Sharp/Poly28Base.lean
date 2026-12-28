module
public import Sharp.TagBranchSolution28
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

/-- Degree filtration on real functions. The pointwise representation is
convenient when pairing derivatives against an evolving measure. -/
inductive Poly {d : ℕ} : ℕ → (Space d → ℝ) → Prop
  | const (n : ℕ) (a : ℝ) : Poly n (fun _ => a)
  | add {n : ℕ} {f g : Space d → ℝ} : Poly n f → Poly n g → Poly n (fun v => f v + g v)
  | smul (a : ℝ) {n : ℕ} {f : Space d → ℝ} : Poly n f → Poly n (fun v => a * f v)
  | step {n : ℕ} {f : Space d → ℝ} : Poly n f → Poly (n+1) f
  | coord (i : Fin d) {n : ℕ} {f : Space d → ℝ} :
      Poly n f → Poly (n+1) (fun v => v i * f v)

theorem Poly.mono (h : Poly n f) (hn : n ≤ m) : Poly m f := by
  induction hn with
  | refl => exact h
  | step h ih => exact ih.step

theorem Poly.smooth (h : Poly n f) : ContDiff ℝ ∞ f := by
  induction h with
  | const => exact contDiff_const
  | add _ _ ha hb => exact ha.add hb
  | smul _ _ ha => exact contDiff_const.mul ha
  | step _ ha => exact ha
  | coord i _ ha => exact (contDiff_apply ℝ (fun _ : Fin d => ℝ) i).mul ha

theorem Poly.mul (h : Poly n f) (hg : Poly m g) :
    Poly (n+m) (fun v => f v * g v) := by
  induction h with
  | const k a => exact (hg.smul a).mono (by omega)
  | add _ _ ha hb => simpa only [add_mul] using ha.add hb
  | smul a _ ha => simpa only [mul_assoc] using ha.smul a
  | step _ ha => exact ha.mono (by omega)
  | coord i _ ha =>
    simp only [mul_assoc]
    exact (ha.coord i).mono (by omega)

theorem Poly.variable (i : Fin d) : Poly 1 (fun v : Space d => v i) := by
  simpa using ((Poly.const (d:=d) 0 1).coord i)

theorem Poly.sub (h : Poly n f) (hg : Poly n g) : Poly n (fun v => f v - g v) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (hg.smul (-1))

theorem Poly.sum {α : Type*} (s : Finset α) {F : α → Space d → ℝ}
    (h : ∀ a ∈ s, Poly n (F a)) : Poly n (fun v => ∑ a ∈ s, F a v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Poly.const (d:=d) n 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun b hb => h b (by simp [hb]))

theorem Poly.pow (h : Poly n f) (m : ℕ) : Poly (n*m) (fun v => f v ^ m) := by
  induction m with
  | zero => simpa using Poly.const (d:=d) 0 1
  | succ m ih => simpa only [pow_succ,Nat.mul_succ] using ih.mul h

#print axioms Poly.smooth
#print axioms Poly.mul
#print axioms Poly.pow

end Dual

end
end Landau.Sharp
