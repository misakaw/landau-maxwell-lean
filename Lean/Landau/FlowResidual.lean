module

public import Landau.RandomEstimate
public import Landau.FlowLaw

@[expose] public section

/-! The left-sum residual in the random initial condition is itself
affine. Its restrictions to the d+1 anchor points are exactly the
residuals already estimated for deterministic starts. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable {S : System d} {K : Diffusion d} {T r b : ℝ} {π : ℕ → ℝ} {N : ℕ}

theorem Partition.enlarge (hp : Partition π N T r) (hr : r ≤ b) : Partition π N T b :=
  ⟨hp.start,hp.endpt,hp.mono,fun i hi => (hp.size i hi).trans hr⟩

namespace Experiment
variable [NeZero d] (E : Experiment d) (ha : S.Affine)

def flowStep (s t : ℝ) (p : World d) := stepIntegral S (fun u => E.flow ha u p)
  (fun a u => E.noise a u p.1) s t

def residual (T : ℝ) (π : ℕ → ℝ) (N : ℕ) (p : World d) :=
  E.flow ha T p - (p.2 + ∑ i ∈ Finset.range N, E.flowStep ha (π i) (π (i+1)) p)

theorem residual_eq (h : Represents S K) (T : ℝ) (π : ℕ → ℝ) (N : ℕ) (p : World d) :
    E.residual ha T π N p = E.flow ha T p -
      itoSum S.drift K E.drivers (E.flow ha) Prod.snd π N p := by
  unfold residual itoSum
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold flowStep stepIntegral itoStep
  rw [h.apply]
  simp only [oriented_sub,brown,drivers]

theorem flowStep_meas (s t : ℝ) : Measurable (E.flowStep ha s t) := by
  have hm a u : Measurable (fun p : World d => E.noise a u p.1) :=
    (E.noise_meas a u).comp measurable_fst
  exact ((measurable_const (a := t-s)).smul
    (S.drift_smooth.continuous.measurable.comp (E.flow_meas ha s))).add
      (Finset.measurable_sum _ fun a _ => ((hm a t).sub (hm a s)).smul
        ((S.noise_smooth a s).continuous.measurable.comp (E.flow_meas ha s)))

theorem residual_meas (T : ℝ) (π : ℕ → ℝ) (N : ℕ) : Measurable (E.residual ha T π N) :=
  (E.flow_meas ha T).sub (measurable_snd.add
    (Finset.measurable_sum (Finset.range N) fun i _ => E.flowStep_meas ha (π i) (π (i+1))))

theorem flowStep_aff (s t : ℝ) (w : Records d) :
    Aff (fun z => E.flowStep ha s t (w,z)) := by
  have hv := E.flow_affine ha s w
  exact ((ha.drift.comp hv).smul (t-s)).add
    (Aff.sum _ fun a _ => ((ha.noise a s).comp hv).smul (E.noise a t w-E.noise a s w))

theorem residual_aff (T : ℝ) (π : ℕ → ℝ) (N : ℕ) (w : Records d) :
    Aff (fun z => E.residual ha T π N (w,z)) :=
  (E.flow_affine ha T w).sub (Aff.identity.add
    (Aff.sum (Finset.range N) fun i _ => E.flowStep_aff ha (π i) (π (i+1)) w))

theorem section_residual (T : ℝ) (π : ℕ → ℝ) (N : ℕ) (z : Space d) :
    (fun w => E.residual ha T π N (w,z)) =ᵐ[E.P]
      (fun w => E.path (ha.atStart z) T w - leftSum (ha.atStart z) π N (E.obs w)) := by
  have hi : ∀ᵐ w ∂E.P, ∀ i : ℕ,
      E.flow ha (π i) (w,z) = E.path (ha.atStart z) (π i) w :=
    ae_all_iff.mpr fun i => E.flow_section ha (π i) z
  filter_upwards [hi,E.flow_section ha T z] with w hw hT
  unfold residual leftSum
  rw [hT]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [flowStep,stepIntegral,hw,path,noise,System.Affine.atStart]

theorem section_small (z : Space d) (ht : 0 ≤ T) (hb : 0 < b) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ (π : ℕ → ℝ) (N : ℕ), Partition π N T r →
      Integrable (fun w => r2 (E.residual ha T π N (w,z))) E.P ∧
      (∫ w, r2 (E.residual ha T π N (w,z)) ∂E.P) ≤ b := by
  obtain ⟨ρ,hρ,hh⟩ := E.left_converges (M := ha.atStart z) ha ht hb
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  intro π N hπ
  have hu := hh π N (hπ.enlarge hr.2.le)
  have he := (E.section_residual ha T π N z).fun_comp r2
  exact ⟨hu.1.congr he.symm,(integral_congr_ae he).trans_le hu.2.le⟩

theorem flow_sde (hc : E.ContinuousPaths) (h : Represents S K)
    {μ : Measure (Space d)} [IsProbabilityMeasure μ] (hμ : SecondMoments μ) :
    IntegralEquation (E.P.prod μ) S.drift K E.drivers (E.flow ha) Prod.snd := by
  refine ⟨E.flow_zero ha μ,E.flow_meas ha,E.flow_paths hc ha,fun T ht ε he => ?_⟩
  obtain ⟨η,hη,hb⟩ := random_tolerance μ he
  have hl := (E.section_small ha 0 ht hη).and
    (eventually_all.mpr fun i : Fin d => E.section_small ha (e i) ht hη)
  obtain ⟨r,hr,h₀,hi⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and hl).exists
  refine ⟨r,hr,fun π N hp => ?_⟩
  have hh := random_int (F := fun w z => E.residual ha T π N (w,z)) hμ
    (E.residual_meas ha T π N) (E.residual_aff ha T π N)
    (h₀ π N hp) (fun i => hi i π N hp)
  simpa only [E.residual_eq ha h] using And.intro hh.1 (hh.2.trans_lt hb)

end Experiment

end
end Landau.Velocity.Walk
