module
public import Sharp.TagThreshold
public import Sharp.TagEntropy28Main
public import Sharp.LabelTail28
public import Sharp.MovingStrong28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Atom Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.style.haveILetI false

variable {d : ℕ} [NeZero d]

/-- At positive time, every finite atomic cloud has a smooth density with a
dimension and time dependent BV bound. The bound is uniform in its atoms and
their positive weights. -/
theorem cloud_bv (hd : 2 ≤ d) (E : Experiment d) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, ∀ {ι : Type} [Fintype ι] (A : Cloud ι d), Standard A.start →
      ∃ f, E.pathLaw A.start t = densityMeasure f ∧ BVBound f C := by
  let B : ℝ := (bandClock d 0 t)⁻¹
  let C : ℝ := 1 + B
  refine ⟨C, ?_⟩
  intro ι inst A hs
  have hδ : MinDiffusion A.start 0 :=
    ⟨le_rfl, by norm_num, fun i => hs.diffusivity_nonneg hd i⟩
  let u : ι → Space d → ℝ := fun k => tagLogKernel A 0 t k
  let ρ : ι → Space d → ℝ := fun k => densityOf (u k)
  let ρmix : Space d → ℝ := fun x => ∑ k, A.p k * ρ k x
  have hderiv : ∀ k, branchDerivative (prescribed A.start)
      (tagHeatBranch A.start 0 (A.z k)) :=
    fun k => tag_branch_derivative hd hs hδ (A.z k)
  have hprep (k : ι) : Prepared (u k) := by
    dsimp [u, tagLogKernel]
    exact (tag_prepared hd hs hδ ht k).1
  have hbranch (k : ι) : tagFlow A k t = law (u k) := by
    dsimp [u, tagLogKernel]
    exact tag_branch_identify hd hs hδ hderiv ht k
  have hprob (k : ι) : IsProbabilityMeasure (tagFlow A k t) :=
    (Cloud.tagged_branches hs hd zero_lt_one k).1.prob t ht.le
  have hρdensity (k : ι) : Density (ρ k) := by
    letI : IsProbabilityMeasure (law (u k)) := by
      rw [← hbranch k]
      exact hprob k
    simpa [ρ, u] using Moving.density (hprep k)
  have hρsmooth (k : ι) : ContDiff ℝ ∞ (ρ k) := by
    dsimp [ρ]
    change ContDiff ℝ ∞ (fun x => Real.exp (u k x))
    exact (hprep k).smooth.exp
  have hρmeas (k : ι) : Measurable (ρ k) := (hρsmooth k).continuous.measurable
  have hinfo (k : ι) (i : Fin d) : info (u k) i ≤ B := by
    dsimp [u, B]
    exact (tag_prepared hd hs hδ ht k).2 i
  have hρbv (k : ι) : BVBound (ρ k) C := by
    letI : IsProbabilityMeasure (law (u k)) := by
      rw [← hbranch k]
      exact hprob k
    have hunit : (∫ x, ρ k x) ≤ 1 := (Moving.unit (hprep k)).le
    have hscaled (i : Fin d) := prepared_scaled_score_bound (hprep k) 1 i
    refine ⟨hρdensity k, hρsmooth k, hunit, ?_, ?_⟩
    · intro i
      simpa [ρ] using (hscaled i).1
    · intro i
      have hb := (hscaled i).2
      simpa [ρ] using (le_trans hb (by nlinarith [hinfo k i]))
  have hρmixdensity : Density ρmix := by
    refine ⟨?_, fun x => Finset.sum_nonneg fun k _ => mul_nonneg (A.positive k).le
      ((hρdensity k).nonneg x)⟩
    change Integrable (fun x => ∑ k, A.p k * ρ k x)
    exact integrable_finsetSum Finset.univ fun k hk =>
      (hρdensity k).integrable.const_mul (A.p k)
  have hρmixsmooth : ContDiff ℝ ∞ ρmix := by
    dsimp [ρmix]
    fun_prop
  have hρmixunit : (∫ x, ρmix x) ≤ 1 := by
    change ∫ x, (∑ k, A.p k * ρ k x) ≤ 1
    rw [integral_finsetSum _]
    · calc
        (∑ k, ∫ x, A.p k * ρ k x) = ∑ k, A.p k * (∫ x, ρ k x) := by
          congr 1
          funext k
          exact integral_const_mul _ _
        _ ≤ ∑ k, A.p k := Finset.sum_le_sum fun k hk =>
          mul_le_of_le_one_right (A.positive k).le (hρbv k).unit
        _ = 1 := A.total
    · intro k hk
      exact (hρdensity k).integrable.const_mul (A.p k)
  have hmixD (i : Fin d) : D i ρmix = fun x => ∑ k, A.p k * D i (ρ k) x := by
    funext x
    dsimp [ρmix]
    rw [D_sum i x _ (fun k y => A.p k * ρ k y)
      (fun k hk => contDiff_const.mul (hρsmooth k))]
    simp (disch := fun_prop) only [D_mul, D_const, zero_mul, zero_add]
  have hρmixder (i : Fin d) : Integrable (D i ρmix) := by
    rw [hmixD]
    exact integrable_finsetSum Finset.univ fun k hk =>
      (hρbv k).der i |>.const_mul (A.p k)
  have hρmixbound (i : Fin d) : (∫ x, |D i ρmix x|) ≤ C := by
    have hterms : ∀ k, Integrable (fun x => |A.p k * D i (ρ k) x|) :=
      fun k => ((hρbv k).der i).const_mul (A.p k) |>.abs
    have hsum : Integrable (fun x => ∑ k, |A.p k * D i (ρ k) x|) :=
      integrable_finsetSum Finset.univ fun k hk => hterms k
    have hpoint : ∀ x, |∑ k, A.p k * D i (ρ k) x| ≤
        ∑ k, |A.p k * D i (ρ k) x| := by
      intro x
      exact Finset.abs_sum_le_sum_abs _ _
    have hleft : Integrable (fun x => |∑ k, A.p k * D i (ρ k) x|) := by
      refine (hρmixder i).abs.congr ?_
      filter_upwards [] with x
      rw [hmixD]
    calc
      (∫ x, |D i ρmix x|) = ∫ x, |∑ k, A.p k * D i (ρ k) x| := by rw [hmixD]
      _ ≤ ∫ x, ∑ k, |A.p k * D i (ρ k) x| := integral_mono_ae
        hleft hsum (ae_of_all _ hpoint)
      _ = ∑ k, ∫ x, |A.p k * D i (ρ k) x| := by
        rw [integral_finsetSum _]
        intro k hk
        exact hterms k
      _ = ∑ k, A.p k * (∫ x, |D i (ρ k) x|) := by
        congr 1
        funext k
        calc
          (∫ x, |A.p k * D i (ρ k) x|) = ∫ x, A.p k * |D i (ρ k) x| := by
            congr 1
            funext x
            rw [abs_mul, abs_of_pos (A.positive k)]
          _ = A.p k * (∫ x, |D i (ρ k) x|) := integral_const_mul _ _
      _ ≤ ∑ k, A.p k * C := Finset.sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_left ((hρbv k).bound i) (A.positive k).le
      _ = C := by rw [← Finset.sum_mul, A.total, one_mul]
  have hρmixbv : BVBound ρmix C :=
    ⟨hρmixdensity, hρmixsmooth, hρmixunit, hρmixder, hρmixbound⟩
  have hmixsol := (Cloud.tagged_branches hs hd zero_lt_one).mixture_flow hs hd
  have hνsol := E.velocity_solution hs hd
  have hmix : E.pathLaw A.start t = A.combine (fun k => tagFlow A k t) :=
    hνsol.1.unique hmixsol.1 (hνsol.2.trans hmixsol.2.symm) ht.le
  have hmeasure : E.pathLaw A.start t = densityMeasure ρmix := by
    calc
      E.pathLaw A.start t = A.combine (fun k => tagFlow A k t) := hmix
      _ = A.combine (fun k => densityMeasure (ρ k)) := by
        congr 1
        funext k
        rw [hbranch k]
        rfl
      _ = densityMeasure ρmix := by
        dsimp [ρmix]
        exact Cloud.combine_densityMeasure A ρ
          (fun k x => (hρdensity k).nonneg x) hρmeas
  exact ⟨ρmix, hmeasure, hρmixbv⟩

end
end Landau.Sharp
