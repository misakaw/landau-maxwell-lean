module
public import Sharp.MovingDensity28
public import Landau.PieceLaw
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Moving

open Landau.Velocity.Atom

variable {j i k : Fin d} {v w : Space d}


open Landau.Velocity.LocalLimit

variable {F : ℕ → Space d → ℝ} {ρ : ℕ → Measure (Space d)} {C M : ℝ}

theorem moment_of_weight {f : Space d → ℝ} (hf : Density f)
    (he : μ = densityMeasure f) (hi : Integrable weight μ) (hb : (∫ x, weight x ∂μ) ≤ M) :
    Moment f M := by
  have hm := (moments_of_weight hi).total.integrable
  have hh := (integral_mono hm hi (fun x => le_add_of_nonneg_left zero_le_one)).trans hb
  rw [he,hf.integral_formula] at hh
  rw [he,hf.integrable_iff] at hm
  exact ⟨hf,hm,hh⟩

theorem identify [IsFiniteMeasure μ] {f : Space d → ℝ}
    (ht : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n => ∫ x, F n x * φ x) atTop (𝓝 (pairing μ φ)))
    (hi : ∀ᶠ n in atTop, Integrable (F n)) (hf : Density f)
    (hg : Tendsto (fun n => LocalLimit.gap (F n) f) atTop (𝓝 0)) :
    μ = densityMeasure f := by
  have := hf.finite
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro φ
  have hφ : Continuous (fun x => φ x) := φ.continuous
  obtain ⟨B,hb⟩ := φ.2.exists_bound_of_continuous hφ
  rw [hf.integral_formula]
  refine tendsto_nhds_unique (ht _ hφ φ.2) (Metric.tendsto_nhds.mpr fun ε hε => ?_)
  have hu := (hg.mul_const B).eventually (gt_mem_nhds (show 0*B < ε by simpa))
  filter_upwards [hi,hu] with n hn h
  exact (test_gap_bound hn hf.integrable hφ hb).trans_lt h

/-- Weak convergence plus two uniform bounds suffices for entropy
convergence. Neither a density nor any integrability condition on the
limiting law is assumed. -/
theorem strong_H [IsProbabilityMeasure μ] (hd : 2 ≤ d)
    (ht : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n => pairing (ρ n) φ) atTop (𝓝 (pairing μ φ)))
    (hb : ∀ᶠ n in atTop, ρ n = densityMeasure (F n) ∧ BVBound (F n) C)
    (hm : ∀ᶠ n in atTop, Integrable weight (ρ n) ∧ (∫ x, weight x ∂ρ n) ≤ M) :
    Density (canonicalDensity μ) ∧ μ = densityMeasure (canonicalDensity μ) ∧
      Integrable (entropyIntegrand (canonicalDensity μ)) ∧
      Tendsto (fun n => H (ρ n)) atTop (𝓝 (H μ)) := by
  have hx : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n => ∫ x, F n x * φ x) atTop (𝓝 (pairing μ φ)) := by
    intro φ hφ hk
    refine (ht φ hφ hk).congr' ?_
    filter_upwards [hb] with n hn
    rw [pairing,hn.1,hn.2.toDensity.integral_formula]
  have hdens : ∀ᶠ n in atTop, Density (F n) ∧ Measurable (F n) ∧ (∫ x, F n x) ≤ 1 ∧
      Approximated (F n) C := by
    filter_upwards [hb] with n h
    refine ⟨h.2.toDensity,h.2.smooth.continuous.measurable,h.2.unit,
      (fun _ => F n),fun _ => h.2,?_⟩
    simpa only [LocalLimit.gap,sub_self,abs_zero,integral_zero] using
      (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))
  have hm' : ∀ᶠ n in atTop, Moment (F n) M := by
    filter_upwards [hb,hm] with n hn hi
    exact moment_of_weight hn.2.toDensity hn.1 hi.1 hi.2
  have hw : TestLimits atTop F := fun φ hφ hk => ⟨_,hx φ hφ hk⟩
  have ha : AgreesLocally atTop F F := fun _ => Eventually.of_forall fun _ _ _ => rfl
  obtain ⟨f,p,L,hf,hp,hL,hu,hl⟩ := strong_limit hw hd hdens ha
    (hm'.mono fun n hn => ⟨hn,fun _ => le_rfl⟩)
  have he := identify hx (hm'.mono fun _ h => h.integrable) hf.toDensity hl
  have h₀ := entropy_control hf hL
  obtain ⟨h₁,h₂⟩ := hf.toDensity.canonical_of_eq he
  refine ⟨h₁,h₂,H_integrable hf.toDensity he (h₀.integrable_entropy hp),?_⟩
  have hc : ∀ᶠ n in atTop, EntropyControl (F n) p L M :=
    (hm'.and hu).mono fun _ hn => entropy_control hn.1 hn.2
  rw [H_eq hf.toDensity he]
  refine (entropy_integral_tendsto_of_localL1 (f := F) hp h₀ hc ?_).congr'
    (hb.mono fun _ hn => (H_eq hn.2.toDensity hn.1).symm)
  intro R _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [hm'] with n hn
  exact setIntegral_le_integral (hn.integrable.sub hf.integrable).abs
    (ae_of_all _ fun _ => abs_nonneg _)

#print axioms strong_H

end Moving

end
end Landau.Sharp
