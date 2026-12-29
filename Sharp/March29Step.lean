module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Abel
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace March
variable {d : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F G : ℝ → E} {T a b ε δ : ℝ}

/-- The interval may start at the singular time 0. Reverse time to
use a right derivative only at strictly positive physical times. -/
theorem step (hf : ContinuousOn F (Icc 0 T))
    (hg : ∀ x ∈ Ioc 0 T, HasDerivAt F (G x) x)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (h : ∀ x ∈ Icc a b, ‖G a-G x‖ ≤ ε) :
    ‖F b-F a-(b-a) • G a‖ ≤ ε*(b-a) := by
  let K := fun x : ℝ => F (-x) + x • G a
  have hc : ContinuousOn K (Icc (-b) (-a)) := by
    exact (hf.comp continuousOn_id.neg (fun x hx =>
      ⟨by change 0 ≤ -x; linarith [hx.2],by change -x ≤ T; linarith [hx.1]⟩)).add
      (continuousOn_id.smul continuousOn_const)
  have hd (x : ℝ) (hx : x ∈ Ico (-b) (-a)) :
      HasDerivWithinAt K (G a-G (-x)) (Ici x) x := by
    have he := (hg (-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩).scomp x
      (hasDerivAt_id' x).neg
    have hh := he.add ((hasDerivAt_id' x).smul_const (G a))
    simpa only [K,Function.comp_def,neg_smul,one_smul,sub_eq_neg_add] using!
      hh.hasDerivWithinAt (s := Ici x)
  have hl (x : ℝ) (hx : x ∈ Ico (-b) (-a)) : ‖G a-G (-x)‖ ≤ ε :=
    h _ ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hh := norm_image_sub_le_of_norm_deriv_right_le_segment hc hd hl (-a)
    (right_mem_Icc.mpr (neg_le_neg hab))
  rw [norm_sub_rev] at hh
  have he : K (-b)-K (-a) = F b-F a-(b-a) • G a := by
    simp only [K,neg_neg,neg_smul,sub_smul]
    abel
  rwa [he,show -a - -b = b-a by ring] at hh

theorem uniform_step (hf : ContinuousOn F (Icc 0 T))
    (hg : ∀ x ∈ Ioc 0 T, HasDerivAt F (G x) x)
    (hc : ContinuousOn G (Icc 0 T)) (he : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → b-a < δ →
      ‖F b-F a-(b-a) • G a‖ ≤ ε*(b-a) := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε he
  refine ⟨δ,hδ,fun a b ha hab hb hd => step hf hg ha hab hb fun x hx => ?_⟩
  rw [← dist_eq_norm]
  exact (hu a ⟨ha,hab.trans hb⟩ x ⟨ha.trans hx.1,hx.2.trans hb⟩
    (by rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hx.1)]
        exact lt_of_le_of_lt (sub_le_sub_right hx.2 _) hd)).le

#print axioms uniform_step

end March
end
end Landau.Sharp
