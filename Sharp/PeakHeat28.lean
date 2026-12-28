module
public import Sharp.PeakLinear28
public import Sharp.TagEntropy28Main
public import Sharp.TagHeatFubini
public import Sharp.TagBranchSolution28
public import Sharp.MovingDensity28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Atom Landau.Velocity.Walk
open MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

variable {d : ℕ} [NeZero d]

namespace Peak

open Landau.Dynamics

variable {m : ℕ}

omit [NeZero d] in
theorem weighted_linear (hd : 2 ≤ d) (M : ℝ → Fin d → ℝ)
    (p : Fin m → ℝ) (hp : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1)
    (u : Fin m → Curve d) (hu : ∀ k, LinearLaw M (u k)) :
    LinearLaw M (fun t => ∑ k, ENNReal.ofReal (p k) • u k t) := by
  have hprob (t : ℝ) (ht : 0 ≤ t) (k : Fin m) : IsProbabilityMeasure (u k t) :=
    (hu k).prob t ht
  have hpair (t : ℝ) (ht : 0 ≤ t) (φ : Space d → ℝ)
      (hφ : ∀ k, Integrable φ (u k t)) :
      pairing (∑ k, ENNReal.ofReal (p k) • u k t) φ =
        ∑ k, p k * pairing (u k t) φ := by
    letI : ∀ k, IsProbabilityMeasure (u k t) := fun k => hprob t ht k
    letI : ∀ k, IsProbabilityMeasure (u k t) := fun k => hprob t ht k
    unfold pairing
    rw [integral_finsetSum_measure
      (μ := fun k => ENNReal.ofReal (p k) • u k t)
      (fun k _ => (hφ k).smul_measure ENNReal.ofReal_ne_top)]
    simp only [integral_smul_measure, ENNReal.toReal_ofReal (hp _), smul_eq_mul]
  refine ⟨hd, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    letI : ∀ k, IsProbabilityMeasure (u k t) := fun k => hprob t ht k
    constructor
    rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hp k), hp1, ENNReal.ofReal_one]
  · intro t ht
    apply moments_of_weight
    letI : ∀ k, IsProbabilityMeasure (u k t) := fun k => hprob t ht k
    change Integrable weight (∑ k, ENNReal.ofReal (p k) • u k t)
    rw [integrable_finsetSum_measure]
    exact fun k _ => by
      have hi : Integrable weight (u k t) :=
        (integrable_const (μ := u k t) (1:ℝ)).add ((hu k).second t ht).total.integrable
      exact hi.smul_measure ENNReal.ofReal_ne_top
  · intro b hb
    choose C hC using fun k => (hu k).bounded b hb
    refine ⟨∑ k, p k * C k, fun t ht => ?_⟩
    letI : ∀ k, IsProbabilityMeasure (u k t) := fun k => hprob t ht.1 k
    rw [integral_finsetSum_measure
      (μ := fun k => ENNReal.ofReal (p k) • u k t)
      (fun k _ => (((hu k).second t ht.1).total.integrable).smul_measure ENNReal.ofReal_ne_top)]
    simp only [integral_smul_measure, ENNReal.toReal_ofReal (hp _), smul_eq_mul]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hC k t ht) (hp k)
  · intro φ hφ hc
    refine (continuousOn_finsetSum Finset.univ fun k _ =>
      (continuousOn_const (c := p k)).mul ((hu k).cont φ hφ hc)).congr ?_
    intro t ht
    letI : ∀ k, IsProbabilityMeasure (u k t) := fun k => hprob t ht k
    exact hpair t ht φ (fun k => hφ.integrable_of_hasCompactSupport hc)
  · intro φ hφ hc
    refine (time_sum p (fun k => (hu k).equation φ hφ hc)).congr_on ?_ ?_
    · intro t ht
      letI : ∀ k, IsProbabilityMeasure (u k t) := fun k => hprob t ht k
      exact (hpair t ht φ (fun k => hφ.continuous.integrable_of_hasCompactSupport hc)).symm
    · intro t ht
      letI : ∀ k, IsProbabilityMeasure (u k t) := fun k => hprob t ht k
      exact (hpair t ht (Landau.Velocity.backward (M t) φ)
        (fun k => (smooth_backward (M t) hφ).continuous.integrable_of_hasCompactSupport
          (compact_backward (M t) hc))).symm

end Peak

namespace Peak

open Landau.Dynamics

variable {m : ℕ} {x : Point m d}

omit [NeZero d] in
theorem weighted_logMix (p : Fin m → ℝ) (hp : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1)
    (μ : Fin m → Measure (Space d)) (hμ : ∀ k, IsProbabilityMeasure (μ k))
    {b : ℝ} (hb : 0 < b) :
    law (logMix (∑ k, ENNReal.ofReal (p k) • μ k) 1 b) =
      ∑ k, ENNReal.ofReal (p k) • law (logMix (μ k) 1 b) := by
  let μmix : Measure (Space d) := ∑ k, ENNReal.ofReal (p k) • μ k
  have hmixprob : IsProbabilityMeasure μmix := by
    constructor
    change (∑ k, ENNReal.ofReal (p k) • μ k) Set.univ = 1
    rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    letI : ∀ k, IsProbabilityMeasure (μ k) := hμ
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hp k), hp1, ENNReal.ofReal_one]
  have hlinear : mix μmix 1 b = fun v => ∑ k, p k * mix (μ k) 1 b v := by
    funext v
    change (∫ y, kernel 1 b v y ∂μmix) = _
    change (∫ y, kernel 1 b v y ∂(∑ k, ENNReal.ofReal (p k) • μ k)) = _
    change _ = ∑ k, p k * (∫ y, kernel 1 b v y ∂μ k)
    rw [integral_finsetSum_measure
      (μ := fun k => ENNReal.ofReal (p k) • μ k)
      (fun k _ => ?_)]
    · simp only [integral_smul_measure, ENNReal.toReal_ofReal (hp _), smul_eq_mul]
    · letI : IsProbabilityMeasure (μ k) := hμ k
      let K : ℝ := (Real.sqrt (Real.pi * (2*b)))⁻¹ ^ d
      have hK : 0 ≤ K := by dsimp [K]; positivity
      have hbase : Integrable (kernel 1 b v) (μ k) := by
        refine Integrable.of_bound (by
          convert ((smooth_kernel_right (r := 1) (s := b) (x := v)).continuous).measurable.aestronglyMeasurable using 1)
          K (ae_of_all _ fun y => ?_)
        rw [Real.norm_eq_abs, abs_of_pos (kernel_pos (r := 1) (x := v) (y := y) hb)]
        exact gauss_bound (x := v - (1:ℝ) • y) hb
      exact hbase.smul_measure ENNReal.ofReal_ne_top
  let ρ : Fin m → Space d → ℝ := fun k => mix (μ k) 1 b
  have hρpos (k : Fin m) (v : Space d) : 0 < ρ k v := by
    dsimp [ρ]
    exact mix_pos v 1 (μ k) hb
  have hρmeas (k : Fin m) : Measurable (ρ k) := by
    dsimp [ρ]
    exact (smooth_mix 1 (μ k) hb).continuous.measurable
  have hsumρ : Density (fun v => ∑ k, p k * ρ k v) := by
    refine ⟨?_, fun v => Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (hρpos k v).le⟩
    have hsum : ∀ k, Integrable (ρ k) := fun k => by
      letI : IsProbabilityMeasure (μ k) := hμ k
      exact (density_mix (r := 1) hb).integrable
    exact integrable_finsetSum Finset.univ fun k hk => (hsum k).const_mul (p k)
  have hden : densityMeasure (fun v => ∑ k, p k * ρ k v) =
      ∑ k, ENNReal.ofReal (p k) • densityMeasure (ρ k) := by
    rw [densityMeasure]
    have hfun : (fun v => ENNReal.ofReal (∑ k, p k * ρ k v)) =
        fun v => ∑' k, ENNReal.ofReal (p k) * ENNReal.ofReal (ρ k v) := by
      funext v
      rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg
        (fun k _ => mul_nonneg (hp k) (hρpos k v).le)]
      simp [ENNReal.ofReal_mul (hp _)]
    have htsum : (fun v => ∑' k, ENNReal.ofReal (p k) * ENNReal.ofReal (ρ k v)) =
        ∑' k, fun v => ENNReal.ofReal (p k) * ENNReal.ofReal (ρ k v) := by
      funext v
      simp only [tsum_fintype, Finset.sum_apply]
    have hwd := withDensity_tsum (μ := volume)
      (f := fun k v => ENNReal.ofReal (p k) * ENNReal.ofReal (ρ k v))
      (fun k => (ENNReal.measurable_ofReal.comp (hρmeas k)).const_mul (ENNReal.ofReal (p k)))
    rw [hfun, htsum, hwd, Measure.sum_fintype]
    apply Finset.sum_congr rfl
    intro k hk
    calc
      volume.withDensity (fun v => ENNReal.ofReal (p k) * ENNReal.ofReal (ρ k v)) =
          volume.withDensity (ENNReal.ofReal (p k) • fun v => ENNReal.ofReal (ρ k v)) := by
        congr 1
      _ = ENNReal.ofReal (p k) • densityMeasure (ρ k) := by
        rw [densityMeasure]
        exact withDensity_smul (ENNReal.ofReal (p k))
          (ENNReal.measurable_ofReal.comp (hρmeas k))
  have hlaw (σ : Measure (Space d)) [IsProbabilityMeasure σ] :
      law (logMix σ 1 b) = densityMeasure (mix σ 1 b) := by
    rw [← densityOf_logMix (μ := σ) 1 hb]
    rfl
  letI : IsProbabilityMeasure μmix := hmixprob
  rw [hlaw μmix, hlinear, hden]
  apply Finset.sum_congr rfl
  intro k hk
  exact congrArg (fun σ => ENNReal.ofReal (p k) • σ) (hlaw (μ k)).symm

theorem residual_heat_candidate (hd : 2 ≤ d) (hx : Valid x) :
    ∃ R : Curve d,
      LinearLaw (tagResidual (reference x) 0) R ∧ R 0 = origin x ∧
      ∀ t, 0 < t →
        lawAt x t = law (logMix (R t) 1 (bandClock d 0 t)) ∧
        Prepared (logMix (R t) 1 (bandClock d 0 t)) ∧
        Density (densityOf (logMix (R t) 1 (bandClock d 0 t))) ∧
        ∀ i, info (logMix (R t) 1 (bandClock d 0 t)) i ≤ (bandClock d 0 t)⁻¹ := by
  obtain ⟨s,C,f,hC,hpres,hbranch⟩ := common_cloud hd hx
  have hδ : MinDiffusion C.start 0 :=
    ⟨le_rfl, by norm_num, fun i => hC.diffusivity_nonneg hd i⟩
  have hres (k : Fin m) : LinearLaw (tagResidual C.start 0)
      (tagResidualCurve C.start 0 (C.z (f k))) :=
    tagResidualSystem_linear_solution hC hd le_rfl (fun i => hC.diffusivity_nonneg hd i)
      (C.z (f k))
  have hcoeff : tagResidual C.start 0 = tagResidual (reference x) 0 := by
    funext t i
    unfold tagResidual
    have hdi : diffusivity C.start i = diffusivity (reference x) i := by
      have hi := congrFun (congrFun hpres 0) i
      simpa only [prescribed_zero] using hi
    rw [hdi]
  let R : Curve d := fun t => ∑ k, ENNReal.ofReal (x.1 k) •
    tagResidualCurve C.start 0 (C.z (f k)) t
  have hRlin : LinearLaw (tagResidual (reference x) 0) R := by
    rw [← hcoeff]
    exact weighted_linear hd (tagResidual C.start 0) x.1 hx.nonneg hx.total
      (fun k => tagResidualCurve C.start 0 (C.z (f k))) hres
  have hlabel (k : Fin m) : label x k = C.z (f k) := by
    have h0 := hbranch 0 le_rfl k
    rw [branch_zero] at h0
    have hc0 := (Cloud.tagged_branches hC hd zero_lt_one (f k)).2
    change tagLaw C.start (C.z (f k)) 1 0 = Measure.dirac (C.z (f k)) at hc0
    change Measure.dirac (label x k) = tagLaw C.start (C.z (f k)) 1 0 at h0
    rw [hc0] at h0
    exact MeasureTheory.injective_dirac h0
  have hR0 : R 0 = origin x := by
    change (∑ k, ENNReal.ofReal (x.1 k) •
      tagResidualCurve C.start 0 (C.z (f k)) 0) = origin x
    rw [origin, atomic]
    apply Finset.sum_congr rfl
    intro k hk
    rw [tagResidualCurve, Walk.System.curve_zero, hlabel k]
  refine ⟨R, hRlin, hR0, ?_⟩
  intro t ht
  have hclock : 0 < bandClock d 0 t := bandClock_pos_of_pos hd le_rfl (by norm_num) ht
  have hderiv : ∀ k : ↥s, branchDerivative (prescribed C.start)
      (tagHeatBranch C.start 0 (C.z k)) :=
    fun k => tag_branch_derivative hd hC hδ (C.z k)
  have hheat (k : Fin m) : branch x t k =
      law (logMix (tagResidualCurve C.start 0 (C.z (f k)) t) 1 (bandClock d 0 t)) := by
    rw [hbranch t ht.le k]
    exact tag_branch_identify hd hC hδ hderiv ht (f k)
  letI : IsProbabilityMeasure (R t) := hRlin.prob t ht.le
  letI : IsProbabilityMeasure (law (logMix (R t) 1 (bandClock d 0 t))) :=
    prob_logMix (R t) 1 hclock
  have hmixLaw : lawAt x t =
      ∑ k, ENNReal.ofReal (x.1 k) •
        law (logMix (tagResidualCurve C.start 0 (C.z (f k)) t) 1 (bandClock d 0 t)) := by
    rw [lawAt]
    apply Finset.sum_congr rfl
    intro k hk
    exact congrArg (fun μ => ENNReal.ofReal (x.1 k) • μ) (hheat k)
  have hweighted := weighted_logMix x.1 hx.nonneg hx.total
    (fun k => tagResidualCurve C.start 0 (C.z (f k)) t)
    (fun k => hres k |>.prob t ht.le) hclock
  have hlaw : lawAt x t = law (logMix (R t) 1 (bandClock d 0 t)) := by
    calc
      lawAt x t = ∑ k, ENNReal.ofReal (x.1 k) •
          law (logMix (tagResidualCurve C.start 0 (C.z (f k)) t) 1 (bandClock d 0 t)) := hmixLaw
      _ = law (logMix (R t) 1 (bandClock d 0 t)) := by
        simpa [R] using hweighted.symm
  have hprep : Prepared (logMix (R t) 1 (bandClock d 0 t)) :=
    (hRlin.second t ht.le).prepared_mix_general 1 hclock
  have hden : Density (densityOf (logMix (R t) 1 (bandClock d 0 t))) :=
    Moving.density hprep
  have hinfo : ∀ i, info (logMix (R t) 1 (bandClock d 0 t)) i ≤ (bandClock d 0 t)⁻¹ :=
    fun i => (hRlin.second t ht.le).info_le_inv _ hclock i
  exact ⟨hlaw, hprep, hden, hinfo⟩

end Peak

end
end Landau.Sharp
