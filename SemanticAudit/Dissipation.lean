module

public import SemanticAudit.Tests
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Definition 2.3 with a genuine vector-valued weak gradient and a product integral. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Landau

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

theorem nonnegative_rep (hh : Admissible h) : rep h =ᵐ[volume] h := by
  filter_upwards [hh.1] with x hx
  exact max_eq_left hx

theorem local_iff (g : V d → V d) : LocallyIntegrable g volume ↔
    ∀ i, LocallyIntegrable (fun v => g v i) volume := by
  simp only [locallyIntegrable_iff, IntegrableOn, integrable_pi_iff]
  exact ⟨fun a i K hk => a K hk i, fun a K hk i => a i K hk⟩

theorem gradient_iff (hh : Admissible h) :
    Gradient h g ↔ Paper.RootGradient h g := by
  have he (i : Fin d) (φ : V d → ℝ) :
      (∫ v, Real.sqrt (rep h v) * derivAt i φ v) =
      ∫ v, Real.sqrt (h v) * Paper.partialD i φ v := by
    apply integral_congr_ae
    filter_upwards [nonnegative_rep hh] with v hv
    rw [hv, partial_eq]
  simp only [Gradient, Paper.RootGradient, local_iff, he]

theorem qform_eq (z x : V d) : qform z x = Paper.form z x := by
  simp only [qform, Paper.form, entry_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem continuous_form :
    Continuous (fun p : V d × V d => Paper.form p.1 p.2) := by
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  by_cases hij : i = j <;> simp only [Paper.A, Paper.radiusSq, hij, ↓reduceIte] <;> fun_prop

theorem cost_eq (hh : Admissible h) (hg : Gradient h g) :
    cost h g = ∫⁻ v, ∫⁻ w, ENNReal.ofReal (h w * Paper.form (v-w) (g v)) := by
  let E := fun p : V d × V d => ENNReal.ofReal (rep h p.2 * qform (p.1-p.2) (g p.1))
  have hr : AEMeasurable (rep h) volume := hh.2.1.aemeasurable.congr (nonnegative_rep hh).symm
  have hz : AEMeasurable (fun p : V d × V d => (p.1 - p.2, g p.1)) volume :=
    (continuous_fst.sub continuous_snd).aemeasurable.prodMk
      hg.1.aestronglyMeasurable.aemeasurable.comp_fst
  have hm : AEMeasurable E volume := by
    simp only [E, qform_eq]
    exact (hr.comp_snd.mul (continuous_form.measurable.comp_aemeasurable hz)).ennreal_ofReal
  change (∫⁻ p, E p ∂(volume.prod volume)) = _
  rw [lintegral_prod _ hm]
  apply lintegral_congr
  intro v
  apply lintegral_congr_ae
  filter_upwards [nonnegative_rep hh] with w hw
  simp only [E, hw, qform_eq]

theorem F_eq (hh : Admissible h) : F h = Paper.fisher h := by
  have h₄ : (4 : ℝ≥0∞) ≠ 0 := by norm_num
  have hfin : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  unfold F Paper.fisher
  rw [ENNReal.mul_iInf_of_ne h₄ hfin]
  refine iInf_congr fun g => ?_
  rw [ENNReal.mul_iInf_of_ne h₄ hfin, ← gradient_iff hh]
  exact iInf_congr fun hg => congrArg ((4 : ℝ≥0∞) * ·) (cost_eq hh hg)

theorem Dcl_eq (hh : Admissible h) : Dcl h = Paper.production h := by
  rw [Dcl, F_eq hh]
  rfl

theorem no_gradient (hg : ¬ ∃ g, Gradient h g) : F h = ⊤ := by
  apply top_unique
  exact le_iInf fun g => le_iInf fun hp => (hg ⟨g, hp⟩).elim

theorem Dcl_zero : Dcl (0 : V d → ℝ) = 0 := by
  have h0 : Gradient (0 : V d → ℝ) (0 : V d → V d) := by
    refine ⟨(integrable_zero _ _ _).locallyIntegrable, ?_⟩
    intro i φ _ _
    simp [rep]
  have hF : F (0 : V d → ℝ) ≤ 0 := by
    refine iInf_le_of_le 0 (iInf_le_of_le h0 ?_)
    simp [cost, rep]
  rw [Dcl, nonpos_iff_eq_zero.mp hF, zero_tsub]

end
end Article
