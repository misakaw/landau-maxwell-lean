module

public import Sharp.Entropy
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

@[expose] public section
namespace Landau.Sharp
open MeasureTheory Filter Topology Set Landau.Velocity
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option linter.style.haveILetI false

/-- Abstract finite-dimensional, compactly supported moment-preserving weights. -/
def WeightApproxHyp {d : ℕ} (μ : Measure (Space d)) : Prop :=
  ∀ (E : Type 0) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Space d → E), Integrable F μ →
      ∃ w : ℕ → Space d → ℝ,
        (∀ n, Measurable (w n) ∧ (∀ x, w n x ∈ Set.Icc (0 : ℝ) 2) ∧
          (∃ k : ℕ, ∀ x, x ∉ Metric.closedBall (0 : Space d) (k : ℝ) → w n x = 0) ∧
          (∫ x, w n x • F x ∂μ) = ∫ x, F x ∂μ) ∧
        ∀ x, Tendsto (fun n => w n x) atTop (𝓝 1)

private def momentData {d : ℕ} (x : Space d) :
    Space d × ((Fin d → Fin d → ℝ) × ℝ) :=
  (x, (fun i j => x i * x j, (1 : ℝ)))

private lemma momentData_integrable {d : ℕ} {μ : Measure (Space d)}
    (h : Standard μ) : Integrable (momentData (d := d)) μ := by
  haveI : IsProbabilityMeasure μ := h.prob
  have hx : Integrable (fun x : Space d => x) μ := by
    apply integrable_pi_iff.mpr
    intro i
    exact (h.velocity i).integrable (by norm_num)
  have hxx : Integrable (fun x : Space d => fun i : Fin d => fun j : Fin d => x i * x j) μ := by
    apply integrable_pi_iff.mpr
    intro i
    apply integrable_pi_iff.mpr
    intro j
    exact (h.mean_raw i j).integrable
  have hone : Integrable (fun _ : Space d => (1 : ℝ)) μ := integrable_const 1
  change Integrable (fun x => (x, (fun i j => x i * x j, (1 : ℝ)))) μ
  exact hx.prodMk (hxx.prodMk hone)

private lemma integral_apply_pi {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {d : ℕ}
    {μ : Measure (Space d)} {f : Space d → ι → E} (hf : Integrable f μ) (i : ι) :
    (∫ x, f x ∂μ) i = ∫ x, f x i ∂μ := by
  simpa using ((ContinuousLinearMap.proj (R := ℝ) i).integral_comp_comm hf).symm

private lemma integral_apply_pi2 {ι κ : Type*} [Fintype ι] [Fintype κ] {d : ℕ}
    {μ : Measure (Space d)} {f : Space d → ι → κ → ℝ} (hf : Integrable f μ)
    (i : ι) (j : κ) :
    (∫ x, f x ∂μ) i j = ∫ x, f x i j ∂μ := by
  exact (congrArg (fun g : κ → ℝ => g j) (integral_apply_pi hf i)).trans
    (integral_apply_pi (hf.eval i) j)

private lemma integral_withDensity_realWeight {d : ℕ} {μ : Measure (Space d)}
    {w : Space d → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (F : Space d → ℝ) :
    (∫ x, F x ∂μ.withDensity (fun x => ENNReal.ofReal (w x))) =
      ∫ x, w x * F x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul (hw.ennreal_ofReal)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top) F]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (hw0 x), smul_eq_mul]

private lemma weighted_measure_le_two {d : ℕ} {μ : Measure (Space d)}
    {w : Space d → ℝ} (hwbox : ∀ x, w x ∈ Set.Icc (0 : ℝ) 2) :
    μ.withDensity (fun x => ENNReal.ofReal (w x)) ≤ (2 : ℝ≥0∞) • μ := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [withDensity_apply _ hs, smul_apply, smul_eq_mul]
  calc
    ∫⁻ x in s, ENNReal.ofReal (w x) ∂μ ≤ ∫⁻ x in s, (2 : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro x
      simpa using ENNReal.ofReal_le_ofReal (hwbox x).2
    _ = (2 : ℝ≥0∞) * μ s := by simp

/-- Compactly supported moment corrections yield standard truncations without changing
the diagonal diffusivities. The finite-dimensional correction hypothesis is isolated. -/
theorem bounded_standard {d : ℕ} {μ : Measure (Space d)} (h : Standard μ)
    (hw : WeightApproxHyp μ) :
    ∃ w : ℕ → Space d → ℝ,
      (∀ n, Measurable (w n) ∧ (∀ x, w n x ∈ Set.Icc (0 : ℝ) 2) ∧
        (∃ k : ℕ, ∀ x, x ∉ Metric.closedBall (0 : Space d) (k : ℝ) → w n x = 0) ∧
        Standard (μ.withDensity (fun x => ENNReal.ofReal (w n x))) ∧
        diffusivity (μ.withDensity (fun x => ENNReal.ofReal (w n x))) = diffusivity μ) ∧
      ∀ x, Tendsto (fun n => w n x) atTop (𝓝 1) := by
  haveI : IsProbabilityMeasure μ := h.prob
  have hdata : Integrable (momentData (d := d)) μ := momentData_integrable h
  obtain ⟨w, hwseq, hlim⟩ := hw (Space d × ((Fin d → Fin d → ℝ) × ℝ))
    (momentData (d := d)) hdata
  refine ⟨w, ?_, hlim⟩
  intro n
  rcases hwseq n with ⟨hmeas, hbox, hcompact, hmoment⟩
  let ν : Measure (Space d) := μ.withDensity (fun x => ENNReal.ofReal (w n x))
  have hw0 (x : Space d) : 0 ≤ w n x := (hbox x).1
  have hwt (x : Space d) : w n x ≤ 2 := (hbox x).2
  have hmoment' : (∫ x, w n x • momentData x ∂μ) = ∫ x, momentData x ∂μ := by
    simpa [momentData] using hmoment
  have hmomentInt : Integrable (fun x => w n x • momentData x) μ := by
    apply hdata.bdd_smul 2 hmeas.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hw0 x)]
    exact hwt x
  have hmassInt : ∫ x, w n x ∂μ = 1 := by
    have hh := congrArg (fun z : Space d × ((Fin d → Fin d → ℝ) × ℝ) => z.2.2) hmoment'
    rw [snd_integral hmomentInt, snd_integral hdata,
      snd_integral hmomentInt.snd, snd_integral hdata.snd] at hh
    simpa [momentData, smul_eq_mul] using hh
  have hwint : Integrable (fun x : Space d => w n x) μ := by
    apply (integrable_const (2 : ℝ)).mono' hmeas.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hw0 x)]
    exact hwt x
  have hmass : ν univ = 1 := by
    change (μ.withDensity (fun x => ENNReal.ofReal (w n x))) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hwint (ae_of_all _ fun x => hw0 x)]
    simp [hmassInt]
  have hνprob : IsProbabilityMeasure ν := ⟨hmass⟩
  have hνle : ν ≤ (2 : ℝ≥0∞) • μ := weighted_measure_le_two hbox
  have hνvel (i : Fin d) : MemLp (fun x : Space d => x i) 2 ν :=
    (h.velocity i).of_measure_le_smul (by simp) hνle
  have hνfirst (i : Fin d) : firstMoment ν i = 0 := by
    rw [firstMoment, integral_withDensity_realWeight hmeas hw0]
    have hfst := congrArg Prod.fst hmoment'
    rw [fst_integral hmomentInt, fst_integral hdata] at hfst
    have hfst' : (∫ x, w n x • x ∂μ) = ∫ x, x ∂μ := by
      simpa [momentData] using hfst
    have hfirstInt : Integrable (fun x => w n x • x) μ := by
      simpa [momentData] using hmomentInt.fst
    have hcoord : ∫ x, w n x * x i ∂μ = ∫ x, x i ∂μ := by
      calc
        ∫ x, w n x * x i ∂μ = (∫ x, w n x • x ∂μ) i := by
          rw [integral_apply_pi hfirstInt i]
          simp [smul_eq_mul]
        _ = (∫ x, x ∂μ) i := congrArg (fun v : Space d => v i) hfst'
        _ = ∫ x, x i ∂μ := integral_apply_pi hdata.fst i
    exact hcoord.trans (h.centered i)
  have hνraw (i j : Fin d) : rawMoment ν i j = rawMoment μ i j := by
    rw [rawMoment, integral_withDensity_realWeight hmeas hw0]
    have hsec := congrArg (fun z : Space d × ((Fin d → Fin d → ℝ) × ℝ) => z.2) hmoment'
    rw [snd_integral hmomentInt, snd_integral hdata] at hsec
    have hmat := congrArg Prod.fst hsec
    rw [fst_integral hmomentInt.snd, fst_integral hdata.snd] at hmat
    have hmat' : (∫ x, w n x • (fun i j => x i * x j) ∂μ) =
        ∫ x, (fun i j => x i * x j) ∂μ := by
      simpa [momentData] using hmat
    have hpair : ∫ x, w n x * (x i * x j) ∂μ = ∫ x, x i * x j ∂μ := by
      calc
        ∫ x, w n x * (x i * x j) ∂μ = (∫ x, w n x • (fun i j => x i * x j) ∂μ) i j := by
          rw [integral_apply_pi2 (by simpa [momentData] using hmomentInt.snd.fst) i j]
          simp [smul_eq_mul]
        _ = (∫ x, (fun i j => x i * x j) ∂μ) i j := congrArg (fun v : Fin d → Fin d → ℝ => v i j) hmat'
        _ = ∫ x, x i * x j ∂μ := integral_apply_pi2 (by simpa [momentData] using hdata.snd.fst) i j
    exact hpair
  have hνdiag (i : Fin d) : diagonal ν i = diagonal μ i := by
    exact hνraw i i
  have hνstandard : Standard ν := by
    refine ⟨?_, hνprob, hνfirst, ?_, ?_⟩
    · exact ⟨hνvel⟩
    · intro i j hij
      rw [hνraw i j, h.diagonalized i j hij]
    · calc
        ∑ i, diagonal ν i = ∑ i, diagonal μ i := Finset.sum_congr rfl fun i _ => hνdiag i
        _ = (d : ℝ) := h.trace
  have hdiff : diffusivity ν = diffusivity μ := by
    ext i
    simp only [diffusivity, hνdiag]
  exact ⟨hmeas, hbox, hcompact, hνstandard, hdiff⟩

#print axioms bounded_standard

end
end Landau.Sharp
