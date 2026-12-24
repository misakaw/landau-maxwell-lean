module

public import SemanticAudit.Product
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

/-! Nonintegrable-integral and extra-score safeguards. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

/-- All moments in (5) are genuinely integrable. Their values cannot come from
the convention for a nonintegrable Bochner integral. -/
theorem Admissible.moments (hh : Admissible h) (i j : Fin d) :
    Integrable (fun v => v i * h v) ∧ Integrable (fun v => v i * v j * h v) := by
  have hb := hh.2.1.add hh.2.2
  have hm := hh.2.1.aestronglyMeasurable
  have hc (k : Fin d) : AEStronglyMeasurable (fun v : V d => v k) volume :=
    (continuous_apply k).aestronglyMeasurable
  have hsq (v : V d) (k : Fin d) : v k * v k ≤ lengthSq v :=
    Finset.single_le_sum (f := fun l => v l * v l) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ k)
  have aux {w : V d → ℝ} (hw : AEStronglyMeasurable w volume)
      (hle : ∀ v, |w v| ≤ 1 + lengthSq v) : Integrable (fun v => w v * h v) := by
    refine hb.mono' (hw.mul hm) ?_
    filter_upwards [hh.1] with v hv
    simp only [Pi.add_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg hv]
    simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right (hle v) hv
  constructor
  · refine aux (hc i) fun v => abs_le.mpr ⟨?_,?_⟩
    · nlinarith [hsq v i, sq_nonneg (v i + 1)]
    · nlinarith [hsq v i, sq_nonneg (v i - 1)]
  · refine aux ((hc i).mul (hc j)) fun v => abs_le.mpr ⟨?_,?_⟩
    · nlinarith [hsq v i, hsq v j, sq_nonneg (v i + v j)]
    · nlinarith [hsq v i, hsq v j, sq_nonneg (v i - v j)]

/-- A measurable score is automatic under the stated differentiability of log h. -/
theorem score_iff (h : V d → ℝ) :
    (∃ p, ClassicalScore h p) ↔
      (∀ v, 0 < h v) ∧ Differentiable ℝ (fun v => Real.log (h v)) := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨hp.positive,hp.logDiff⟩
  · rintro ⟨hh,hd⟩
    refine ⟨fun v i => derivAt i (fun x => Real.log (h x)) v, hh,
      Measurable.aemeasurable (Measurable.of_eval fun i => ?_), hd, fun _ _ => rfl⟩
    exact measurable_fderiv_apply_const ℝ (fun x => Real.log (h x)) (Pi.single i 1)

/-- Exactly Tabary's product integral on a positive input with differentiable logarithm.
The vector field, its measurability and all finiteness conditions are absent. -/
theorem tabary_direct (hd : 2 ≤ d) (ha : Admissible h) (hp : ∀ x, 0 < h x)
    (hdiff : Differentiable ℝ (fun v => Real.log (h v))) : TabaryD h = Dcl h := by
  obtain ⟨p,hc⟩ := (score_iff h).mpr ⟨hp,hdiff⟩
  exact hc.tabary.trans (hc.equality hd ha)

/-- The time-zero rate applied directly to the formula of Tabary. -/
theorem tabary_direct_decay (hd : 2 ≤ d) (hw : Weak f f₀) (hu : mass f₀ = 1)
    (hp : ∀ x, 0 < f₀ x) (hf : Differentiable ℝ (fun v => Real.log (f₀ v)))
    (ht : 0 < t) {α : ℝ} (hα : α ≤ 2) :
    ∃ h, h =ᵐ[volume] f t ∧ ContDiff ℝ ∞ h ∧ (∀ x, 0 < h x) ∧
      TabaryD h ≠ ⊤ ∧ TabaryD h ≤ TabaryD f₀ * ENNReal.ofReal (Real.exp (-α*t)) := by
  obtain ⟨h,he,hs,hpos⟩ := hw.smooth_slice hd (hu.symm ▸ zero_lt_one) ht
  have hr : Represents h _ (f t) := ⟨he,ClassicalScore.smooth_score hpos hs⟩
  refine ⟨h,he,hs,hpos,?_⟩
  rw [Represents.tabary_value hd (hw.slices _ ht.le) hr,tabary_direct hd hw.input hp hf]
  exact ⟨hw.finite_positive hd ht, hw.unit_rate hd hu hα ht.le⟩

end
end Article
