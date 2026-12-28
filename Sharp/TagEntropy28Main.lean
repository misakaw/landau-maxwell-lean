module
public import Sharp.TagEntropy28Mixture
public import Sharp.TagRestartKernel28
public import Sharp.TagBranchSolution28
public import Sharp.MovingDensity28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Atom Landau.Velocity.Walk
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.style.haveILetI false

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] {A : Cloud ι d}

private theorem tag_entropy_gap_as_kl (E : Experiment d) (hd : 2 ≤ d)
    (hs : Standard A.start) (t : ℝ) (ht : 0 < t) :
    ((∑ k, A.p k * entropyAt (tagFlow A k) t) - entropyAt (E.pathLaw A.start) t =
      ∑ k, A.p k *
        (InformationTheory.klDiv (tagFlow A k t) (E.pathLaw A.start t)).toReal) ∧
    (∀ k, InformationTheory.klDiv (tagFlow A k t) (E.pathLaw A.start t) ≠ ⊤) := by
  let ν := E.pathLaw A.start
  let u : ι → Space d → ℝ := fun k => tagLogKernel A 0 t k
  let ρ : ι → Space d → ℝ := fun k => densityOf (u k)
  let ρmix : Space d → ℝ := fun x => ∑ k, A.p k * ρ k x
  have hδ : MinDiffusion A.start 0 :=
    ⟨le_rfl, by norm_num, fun i => hs.diffusivity_nonneg hd i⟩
  have hderiv : ∀ k, branchDerivative (prescribed A.start) (tagHeatBranch A.start 0 (A.z k)) :=
    fun k => tag_branch_derivative hd hs hδ (A.z k)
  have hprep (k : ι) : Prepared (u k) := by
    dsimp [u, tagLogKernel]
    exact (tag_prepared hd hs hδ ht k).1
  have hbranch (k : ι) : tagFlow A k t = law (u k) := by
    dsimp [u]
    exact tag_branch_identify hd hs hδ hderiv ht k
  have htagprob (k : ι) : IsProbabilityMeasure (tagFlow A k t) :=
    (Cloud.tagged_branches hs hd zero_lt_one k).1.prob t ht.le
  have hρ (k : ι) : Density (ρ k) := by
    letI : IsProbabilityMeasure (law (u k)) := by
      rw [← hbranch k]
      exact htagprob k
    simpa [ρ, u] using Moving.density (hprep k)
  have hρmeas (k : ι) : Measurable (ρ k) := by
    dsimp [ρ]
    exact (Real.continuous_exp.comp (hprep k).smooth.continuous).measurable
  have hρmixMeas : Measurable ρmix := by
    dsimp [ρmix]
    exact Finset.univ.measurable_sum fun k hk => measurable_const.mul (hρmeas k)
  have hνsol := E.velocity_solution hs hd
  have hmixsol := (Cloud.tagged_branches hs hd zero_lt_one).mixture_flow hs hd
  have hmix : ν t = A.combine (fun k => tagFlow A k t) := by
    exact hνsol.1.unique hmixsol.1 (hνsol.2.trans hmixsol.2.symm) ht.le
  have hmixDensity : ν t = densityMeasure ρmix := by
    calc
      ν t = A.combine (fun k => tagFlow A k t) := hmix
      _ = A.combine (fun k => densityMeasure (ρ k)) := by
        congr 1
        funext k
        rw [hbranch k]
        rfl
      _ = densityMeasure ρmix := by
        dsimp [ρmix]
        exact Landau.Sharp.Cloud.combine_densityMeasure A ρ
          (fun k x => (hρ k).nonneg x) hρmeas
  have hρmix : Density ρmix := by
    refine ⟨?_, fun x => Finset.sum_nonneg fun k _ => mul_nonneg (A.positive k).le ((hρ k).nonneg x)⟩
    change Integrable (fun x => ∑ k, A.p k * ρ k x)
    exact integrable_finsetSum Finset.univ fun k hk => (hρ k).integrable.const_mul (A.p k)
  have hνprob : IsProbabilityMeasure (ν t) := by
    rw [hmix]
    letI : ∀ k, IsProbabilityMeasure (tagFlow A k t) := htagprob
    exact A.probability _
  letI : IsProbabilityMeasure (densityMeasure ρmix) := hmixDensity ▸ hνprob
  have huInt (k : ι) : Integrable (u k) (tagFlow A k t) := by
    letI : IsProbabilityMeasure (law (u k)) := by
      rw [← hbranch k]
      exact htagprob k
    rw [hbranch k]
    exact Moving.integrable_log hd (hprep k)
  have htotalEntInt : Integrable (entropyIntegrand (canonicalDensity (ν t))) :=
    hνsol.1.entropy_integrable_positive (static_estimate hd) ht
  have hcanρ : canonicalDensity (ν t) =ᵐ[volume] ρmix := hρmix.canonical_ae hmixDensity
  have hlogMix : Integrable (fun x => Real.log (ρmix x)) (ν t) := by
    have hEntρ : Integrable (entropyIntegrand ρmix) := by
      exact htotalEntInt.congr <| by
        filter_upwards [hcanρ] with x hx
        simp [entropyIntegrand, hx]
    have hlogρ : Integrable (fun x => Real.log (ρmix x)) (densityMeasure ρmix) := by
      apply hρmix.integrable_iff.mpr
      exact hEntρ
    simpa [hmixDensity] using hlogρ
  have hlogEach (k : ι) : Integrable (fun x => Real.log (ρmix x)) (tagFlow A k t) := by
    have hlogCombine : Integrable (fun x => Real.log (ρmix x))
        (A.combine (fun j => tagFlow A j t)) := by
      simpa [hmix] using hlogMix
    exact Landau.Sharp.Cloud.integrable_component_of_combine A
      (fun j => tagFlow A j t) hlogCombine k
  have hHk (k : ι) : entropyAt (tagFlow A k) t = ∫ x, u k x ∂tagFlow A k t := by
    letI : IsProbabilityMeasure (law (u k)) := by
      rw [← hbranch k]
      exact htagprob k
    calc
      entropyAt (tagFlow A k) t = ∫ x, u k x ∂law (u k) :=
        Moving.entropy_eq (hprep k) (hbranch k)
      _ = ∫ x, u k x ∂tagFlow A k t := by rw [← hbranch k]
  have hH : entropyAt ν t = ∫ x, Real.log (ρmix x) ∂ν t := by
    rw [entropyAt]
    calc
      (∫ x, entropyIntegrand (canonicalDensity (ν t)) x) =
          ∫ x, entropyIntegrand ρmix x := integral_congr_ae (by
            filter_upwards [hcanρ] with x hx
            simp [entropyIntegrand, hx])
      _ = ∫ x, Real.log (ρmix x) ∂densityMeasure ρmix := by
        change (∫ x, ρmix x * Real.log (ρmix x)) = _
        rw [← hρmix.integral_formula (fun x => Real.log (ρmix x))]
      _ = ∫ x, Real.log (ρmix x) ∂ν t := by rw [hmixDensity]
  have hac (k : ι) : tagFlow A k t ≪ ν t := by
    rw [hmix]
    exact Landau.Sharp.Cloud.component_absolutelyContinuous_combine A
      (fun j => tagFlow A j t) k
  have hρbranch (k : ι) : tagFlow A k t = densityMeasure (ρ k) := by
    rw [hbranch k]
    rfl
  have hllr (k : ι) :
      llr (tagFlow A k t) (ν t) =ᵐ[tagFlow A k t]
        fun x => u k x - Real.log (ρmix x) := by
    have hposmix : ∀ x, 0 < ρmix x := by
      intro x
      dsimp [ρmix]
      have hterm : 0 < A.p k * ρ k x := by
        dsimp [ρ]
        exact mul_pos (A.positive k) (Real.exp_pos _)
      have hle : A.p k * ρ k x ≤ ∑ j, A.p j * ρ j x :=
        Finset.single_le_sum (f := fun j => A.p j * ρ j x)
          (fun j hj => mul_nonneg (A.positive j).le ((hρ j).nonneg x)) (Finset.mem_univ k)
      exact lt_of_lt_of_le hterm hle
    have h := llr_densityMeasure_of_pos (ρ k) ρmix (hρmeas k)
      hρmixMeas (fun x => by dsimp [ρ, densityOf]; exact Real.exp_pos _) hposmix
    rw [← hρbranch k, ← hmixDensity] at h
    filter_upwards [h] with x hx
    simpa [u, ρ, densityOf, Real.log_exp] using hx
  have hllrInt (k : ι) : Integrable (llr (tagFlow A k t) (ν t)) (tagFlow A k t) := by
    have hsub := (huInt k).sub (hlogEach k)
    exact hsub.congr (hllr k).symm
  have hfinite (k : ι) : InformationTheory.klDiv (tagFlow A k t) (ν t) ≠ ⊤ := by
    rw [InformationTheory.klDiv_of_ac_of_integrable (hac k) (hllrInt k)]
    exact ENNReal.ofReal_ne_top
  have hgap := Cloud.weighted_entropy_gap_eq_kl A (fun k => tagFlow A k t) (ν t)
    (fun k => entropyAt (tagFlow A k) t) (entropyAt ν t) u (fun x => Real.log (ρmix x))
    hmix hHk hH (fun k => huInt k) hlogEach hac hllr
  exact ⟨hgap, hfinite⟩

/-- The mutual information of the initial atom label and the velocity is
nonincreasing between positive times. -/
theorem tag_entropy_drop (E : Experiment d) (hd : 2 ≤ d) (hs : Standard A.start)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    entropyAt (E.pathLaw A.start) a - entropyAt (E.pathLaw A.start) b ≤
      ∑ k, A.p k * (entropyAt (tagFlow A k) a - entropyAt (tagFlow A k) b) := by
  obtain ⟨κ, hκ, hpush⟩ := tag_restart_kernel E hd hs ha hab
  letI : IsMarkovKernel κ := hκ
  have hgapA := tag_entropy_gap_as_kl (A := A) E hd hs a ha
  have hgapB := tag_entropy_gap_as_kl (A := A) E hd hs b (ha.trans hab)
  have htagprobA (k : ι) : IsProbabilityMeasure (tagFlow A k a) :=
    (Cloud.tagged_branches hs hd zero_lt_one k).1.prob a ha.le
  have htagprobB (k : ι) : IsProbabilityMeasure (tagFlow A k b) :=
    (Cloud.tagged_branches hs hd zero_lt_one k).1.prob b (ha.trans hab).le
  letI : ∀ k, IsProbabilityMeasure (tagFlow A k a) := htagprobA
  letI : ∀ k, IsProbabilityMeasure (tagFlow A k b) := htagprobB
  have hmixA : E.pathLaw A.start a = A.combine (fun k => tagFlow A k a) := by
    obtain ⟨hv, h0⟩ := E.velocity_solution hs hd
    obtain ⟨hm, hm0⟩ := (Cloud.tagged_branches hs hd zero_lt_one).mixture_flow hs hd
    exact hv.unique hm (h0.trans hm0.symm) ha.le
  have hmixB : E.pathLaw A.start b = A.combine (fun k => tagFlow A k b) := by
    obtain ⟨hv, h0⟩ := E.velocity_solution hs hd
    obtain ⟨hm, hm0⟩ := (Cloud.tagged_branches hs hd zero_lt_one).mixture_flow hs hd
    exact hv.unique hm (h0.trans hm0.symm) (ha.trans hab).le
  letI : IsProbabilityMeasure (E.pathLaw A.start a) := by
    rw [hmixA]
    exact A.probability _
  letI : IsProbabilityMeasure (E.pathLaw A.start b) := by
    rw [hmixB]
    exact A.probability _
  have hpushMix : κ ∘ₘ E.pathLaw A.start a = E.pathLaw A.start b := by
    calc
      κ ∘ₘ E.pathLaw A.start a = κ ∘ₘ A.combine (fun k => tagFlow A k a) := by rw [hmixA]
      _ = A.combine (fun k => κ ∘ₘ tagFlow A k a) := by
        rw [Cloud.combine, ← Measure.sum_fintype]
        change (Measure.sum (fun k => ENNReal.ofReal (A.p k) • tagFlow A k a)).bind κ = _
        rw [Measure.bind_sum (m := fun k => ENNReal.ofReal (A.p k) • tagFlow A k a)
          (f := κ) κ.aemeasurable, Measure.sum_fintype, Cloud.combine]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Measure.bind_smul (ENNReal.ofReal (A.p k)) (tagFlow A k a)
          κ.measurable.aemeasurable]
      _ = A.combine (fun k => tagFlow A k b) := by
        congr 1
        funext k
        exact hpush k
      _ = E.pathLaw A.start b := hmixB.symm
  have hcontract := Landau.Sharp.Cloud.entropy_gap_contract_of_common_kernel A κ
    (fun k => tagFlow A k a) (fun k => tagFlow A k b)
    (E.pathLaw A.start a) (E.pathLaw A.start b)
    (fun k => entropyAt (tagFlow A k) a) (fun k => entropyAt (tagFlow A k) b)
    (entropyAt (E.pathLaw A.start) a) (entropyAt (E.pathLaw A.start) b)
    hpush hpushMix
    hgapA.2 hgapA.1 hgapB.1
  calc
    _ ≤ (∑ k, A.p k * entropyAt (tagFlow A k) a) -
        ∑ k, A.p k * entropyAt (tagFlow A k) b := hcontract
    _ = ∑ k, A.p k * (entropyAt (tagFlow A k) a - entropyAt (tagFlow A k) b) := by
      rw [← Finset.sum_sub_distrib]
      congr 1
      funext k
      ring

#print axioms tag_entropy_drop

end
end Landau.Sharp
