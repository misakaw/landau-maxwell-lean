module
public import Sharp.PinForm29Identity
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace PinForm
variable {d : ℕ}

open ProbabilityTheory
open scoped NNReal Matrix BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : ℕ}
  {B : Fin q → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {o : Ω}
  {z u w : Space q} {a b c t : ℝ}
variable (E : Ensemble Ω q)

def Centered : Prop :=
  ∀ z : Space q, MemLp (fun o => z ⬝ᵥ vector E o) 2 E.law ∧
    (∫ o, z ⬝ᵥ vector E o ∂E.law) = 0 ∧
    (∫ o, (z ⬝ᵥ vector E o)^2 ∂E.law) = 8*r2 z/45

theorem shifted (m : Centered E) (z : Space q) (a : ℝ) :
    Integrable (fun o => (a+z ⬝ᵥ vector E o)^2) E.law ∧
    (∫ o, (a+z ⬝ᵥ vector E o)^2 ∂E.law) = a^2+8*r2 z/45 := by
  obtain ⟨hi,h₁,h₂⟩ := m z
  have hz := hi.integrable (by norm_num)
  have he : (fun o => (a+z ⬝ᵥ vector E o)^2) =
      fun o => a^2+(2*a)*(z ⬝ᵥ vector E o)+(z ⬝ᵥ vector E o)^2 := by funext o; ring
  have ha : Integrable (fun o => a^2+(2*a)*(z ⬝ᵥ vector E o)) E.law :=
    (integrable_const (μ:=E.law) (a^2)).add (hz.const_mul (2*a))
  rw [he]
  refine ⟨ha.add hi.integrable_sq,?_⟩
  rw [integral_add ha hi.integrable_sq,integral_add (integrable_const _) (hz.const_mul _),
    integral_const_mul,h₁,h₂]
  simp

theorem max_bound (a b c : ℝ) :
    ((c+max 0 a)-(c+max 0 b))^2 ≤ (a-b)^2 := by
  rcases le_total 0 a with ha | ha
  · rw [max_eq_right ha]
    rcases le_total 0 b with hb | hb
    · rw [max_eq_right hb]; exact le_of_eq (by ring)
    rw [max_eq_left hb]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hb,sq_nonneg b]
  rw [max_eq_left ha]
  rcases le_total 0 b with hb | hb
  · rw [max_eq_right hb]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ha hb,sq_nonneg a]
  rw [max_eq_left hb,sub_self]
  simpa using sq_nonneg (a-b)

theorem spread (m : Centered E) (c : ℝ) (w z u : Space q) (a b : ℝ) :
    Integrable (fun o => (guarded E c w u b o-guarded E c w z a o)^2) E.law ∧
      (∫ o, (guarded E c w u b o-guarded E c w z a o)^2 ∂E.law) ≤
        (a-b)^2+8*r2 (z-u)/45 := by
  have hm : Measurable (fun o => (guarded E c w u b o-guarded E c w z a o)^2) := by
    unfold guarded flow baseline evalStats dotProduct
    fun_prop
  obtain ⟨hi,he⟩ := shifted E m (z-u) (a-b)
  have hh (o : Ω) : (guarded E c w u b o-guarded E c w z a o)^2 ≤
      (a-b+(z-u) ⬝ᵥ vector E o)^2 := by
    rw [← neg_sub (guarded E c w z a o) (guarded E c w u b o),neg_sq]
    refine (max_bound (flow E w z a o) (flow E w u b o) c).trans (le_of_eq ?_)
    rw [flow,flow,sub_dotProduct]
    ring
  have hg : Integrable (fun o => (guarded E c w u b o-guarded E c w z a o)^2) E.law := by
    refine hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun o => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hh o
  exact ⟨hg,(integral_mono hg hi hh).trans he.le⟩

#print axioms spread

end PinForm
end
end Landau.Sharp
