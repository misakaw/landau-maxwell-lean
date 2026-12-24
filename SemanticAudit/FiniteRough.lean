module

public import SemanticAudit.BumpInput
public import SemanticAudit.RescaleInput
public import SemanticAudit.Realization

@[expose] public section

/-! A nonclassical initial density for which the estimate is a genuinely finite bound. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Landau

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ : V d → ℝ} {s t m : ℝ}

/-- The initial datum has no classical score even up to a change of representative.
Its positive finite dissipation is detected by a genuine solution of the original
divergence equation at every sufficiently small positive time. -/
theorem finite_nonclassical (hd : 2 ≤ d) :
    ∃ U G : ℝ → V d → ℝ, Admissible (U 0) ∧ Normalized (U 0) ∧
      Continuous (U 0) ∧ HasCompactSupport (U 0) ∧ (∀ x, 0 ≤ U 0 x) ∧
      (¬ ∃ H p, Represents H p (U 0)) ∧ 0 < Dcl (U 0) ∧ Dcl (U 0) ≠ ⊤ ∧
      TabaryCauchy U G (U 0) ∧ Weak U (U 0) ∧
      (∀ t : ℝ, 0 < t → TabaryD (U t) < Dcl (U 0) * ENNReal.ofReal (Real.exp (-2*t))) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), 0 < TabaryD (U t)) := by
  obtain ⟨h,ha,hc,hk,hp,hm,hD,hf⟩ := bump_input hd
  obtain ⟨k,hk,hn,hcont,hcp,hpos,hno,hlo,hfin⟩ :=
    rescale_input hd ha hc hk hp hm hD hf
  obtain ⟨U,G,hc,hzero,hs,_⟩ := same_solutions d hd k hk hn
  have hw := hc.weak hd
  have hm : 0 < mass k := hn.1.symm ▸ zero_lt_one
  refine ⟨U,G,?_⟩
  rw [hzero]
  refine ⟨hk,hn,hcont,hcp,hpos,hno,hlo,hfin,hc,hw,?_,?_⟩
  · intro t ht
    have hprev : 0 < Paper.production (U 0) := by
      rw [hzero,← Dcl_eq hk]
      exact hlo
    have hlt := Paper.strict hd (weak_iff.mp hw) zero_lt_one hn.1 le_rfl ht hprev
    rw [sub_zero,mul_one,hzero,← Dcl_eq hk,← Dcl_eq (hw.slices t ht.le),mul_comm] at hlt
    rw [(hs t ht).2.2.2]
    exact hlt
  · exact (hc.trace_dissipation hd hm).eventually (lt_mem_nhds hlo)

end
end Article
