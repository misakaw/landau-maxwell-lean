module
public import Sharp.BlurPosition28
public import Sharp.BlurGram28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.style.haveILetI false

variable {d : ℕ} [NeZero d] {μ ρ : Measure (Space d)}

namespace Shift

/-- Splitting a centered response into its transverse part, its axial part,
and a record-only baseline. -/
theorem Blur.centered_split (E : Experiment d) (j i : Fin d) (a s : ℝ)
    (ha : 0 < a) (p : World d) :
    Blur.centered E ρ a s p i = sideCentered E ρ j s p i +
      a * clockPosition E ρ s (p.1,0) i +
      p.2 j * ((clockPosition E ρ s (p.1,e j) -
        clockPosition E ρ s (p.1,0)) i - Real.exp (-2*s) * e j i) := by
  rcases p with ⟨w,z⟩
  let F : Space d → Space d := fun v => clockPosition E ρ s (w,v)
  have hz : z = off j z + z j • e j := by
    ext k
    by_cases hk : k = j
    · subst k
      simp [off]
    · simp [off, e]
  have haff : Aff F := E.flow_affine (clock_affine ρ s) 1 w
  have hlin : F z - F 0 = (F (off j z) - F 0) + z j • (F (e j) - F 0) := by
    have h := haff (off j z) (e j) (z j)
    rw [← hz] at h
    calc
      F z - F 0 = (F z - F (off j z)) + (F (off j z) - F 0) := by abel
      _ = z j • (F (e j) - F 0) + (F (off j z) - F 0) := by rw [h]
      _ = _ := by abel
  rw [Blur.centered, Blur.position_affine E ρ ha s (w,z)]
  simp only [sideCentered, sideResponse, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hcoord := congrFun hlin i
  dsimp only [F] at hcoord
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcoord
  have hzi : z i = off j z i + z j * e j i := by
    have := congrFun hz i
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
  dsimp only [off] at hcoord ⊢
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination hcoord

theorem sideCentered_decompose (E : Experiment d) (j i : Fin d) (s : ℝ)
    (p : World d) :
    sideCentered E ρ j s p i = ∑ k,
      ((clockPosition E ρ s (p.1,e k) - clockPosition E ρ s (p.1,0)) i -
        Real.exp (-2*s) * e k i) * off j p.2 k := by
  rcases p with ⟨w,z⟩
  rw [sideCentered, sideResponse_decompose]
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hoff : off j z i = ∑ k, e k i * off j z k := by
    simp [e]
  rw [hoff]
  change (∑ x ∈ Finset.univ, off j z x *
      (clockPosition E ρ s (w,e x) i - clockPosition E ρ s (w,0) i)) -
      Real.exp (-2*s) * (∑ x ∈ Finset.univ, e x i * off j z x) =
    ∑ x ∈ Finset.univ, (clockPosition E ρ s (w,e x) i -
      clockPosition E ρ s (w,0) i - Real.exp (-2*s) * e x i) * off j z x
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- L² bound with independent coefficient law and label law. -/
theorem sideCentered_mem_general (E : Experiment d) (hd : 2 ≤ d)
    (hr : Standard ρ) (hs : Standard μ) (j i : Fin d) (t : ℝ) (ht : 0 < t) :
    MemLp (fun p : World d => sideCentered E ρ j t p i) 2 (E.P.prod μ) := by
  haveI : IsProbabilityMeasure μ := hs.prob
  have hterm (k : Fin d) : MemLp (fun p : World d =>
      ((clockPosition E ρ t (p.1,e k) - clockPosition E ρ t (p.1,0)) i -
        Real.exp (-2*t) * e k i) * off j p.2 k) 2 (E.P.prod μ) := by
    have hA : MemLp (fun w : Records d =>
        (clockPosition E ρ t (w,e k) - clockPosition E ρ t (w,0)) i -
          Real.exp (-2*t) * e k i) 2 E.P :=
      (fixed_side_response_mem E hd hr (e k) t ht i).sub
        (memLp_const (Real.exp (-2*t) * e k i))
    have hB := off_mem hs j k
    have hsq : Integrable (fun p : World d =>
        ((clockPosition E ρ t (p.1,e k) - clockPosition E ρ t (p.1,0)) i -
          Real.exp (-2*t) * e k i)^2 * (off j p.2 k)^2) (E.P.prod μ) :=
      (hA.integrable_sq).mul_prod hB.integrable_sq
    have hmA : Measurable (fun p : World d =>
        (clockPosition E ρ t (p.1,e k) - clockPosition E ρ t (p.1,0)) i -
          Real.exp (-2*t) * e k i) := by
      exact ((measurable_pi_apply i).comp
        (((clock_meas E ρ t).comp (measurable_fst.prodMk measurable_const)).sub
          ((clock_meas E ρ t).comp (measurable_fst.prodMk measurable_const)))).sub
            measurable_const
    have hmB : Measurable (fun p : World d => off j p.2 k) := by
      unfold off
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hk : Measurable (fun p : World d => p.2 k) :=
        (measurable_pi_apply k).comp measurable_snd
      have hj : Measurable (fun p : World d => p.2 j) :=
        (measurable_pi_apply j).comp measurable_snd
      have hc : Measurable (fun p : World d => p.2 j * e j k) := hj.mul_const (e j k)
      exact hk.sub hc
    have hm := hmA.mul hmB
    have hsq' : Integrable (fun p : World d =>
        (((clockPosition E ρ t (p.1,e k) - clockPosition E ρ t (p.1,0)) i -
          Real.exp (-2*t) * e k i) * off j p.2 k)^2) (E.P.prod μ) := by
      convert hsq using 1
      ext p
      ring
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
    exact hsq'
  have hsum : MemLp (fun p : World d => ∑ k,
      ((clockPosition E ρ t (p.1,e k) - clockPosition E ρ t (p.1,0)) i -
        Real.exp (-2*t) * e k i) * off j p.2 k) 2 (E.P.prod μ) := by
    classical
    have hs' (s : Finset (Fin d)) : MemLp (fun p : World d => ∑ k ∈ s,
        ((clockPosition E ρ t (p.1,e k) - clockPosition E ρ t (p.1,0)) i -
          Real.exp (-2*t) * e k i) * off j p.2 k) 2 (E.P.prod μ) := by
      induction s using Finset.induction_on with
      | empty =>
          change MemLp (fun _ : World d => (0:ℝ)) 2 (E.P.prod μ)
          exact MemLp.zero'
      | @insert k s hk ih =>
          have heq : (fun p : World d => ∑ x ∈ insert k s,
              ((clockPosition E ρ t (p.1,e x) - clockPosition E ρ t (p.1,0)) i -
                Real.exp (-2*t) * e x i) * off j p.2 x) =
              fun p => ((clockPosition E ρ t (p.1,e k) - clockPosition E ρ t (p.1,0)) i -
                Real.exp (-2*t) * e k i) * off j p.2 k + ∑ x ∈ s,
                  ((clockPosition E ρ t (p.1,e x) - clockPosition E ρ t (p.1,0)) i -
                    Real.exp (-2*t) * e x i) * off j p.2 x := by
            funext p
            simp [Finset.sum_insert, hk]
          rw [heq]
          exact (hterm k).add ih
    simpa using hs' Finset.univ
  exact hsum.ae_eq (ae_of_all _ fun p => (sideCentered_decompose E j i t p).symm)

omit [NeZero d] in
theorem off_mean_zero (hs : Standard μ) (j k : Fin d) :
    Mean μ 0 (fun z : Space d => off j z k) := by
  letI : IsProbabilityMeasure μ := hs.prob
  have hk := hs.toSecondMoments.velocity k
  have hj := hs.toSecondMoments.velocity j
  have heq : (fun z : Space d => off j z k) = fun z => z k - e j k * z j := by
    funext z
    simp [off, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hki := hk.integrable (by norm_num)
  have hji := hj.integrable (by norm_num)
  have hki0 : (∫ z, z k ∂μ) = 0 := by simpa [firstMoment] using hs.centered k
  have hji0 : (∫ z, z j ∂μ) = 0 := by simpa [firstMoment] using hs.centered j
  refine ⟨(off_mem hs j k).integrable (by norm_num), ?_⟩
  rw [heq, integral_sub hki (hji.const_mul _)]
  rw [integral_const_mul, hki0, hji0]
  ring

omit [NeZero d] in
theorem axis_off_mean_zero (hs : Standard μ) (j k : Fin d) :
    Mean μ 0 (fun z : Space d => z j * off j z k) := by
  letI : IsProbabilityMeasure μ := hs.prob
  have hj := hs.toSecondMoments.velocity j
  have hk := hs.toSecondMoments.velocity k
  have ho := off_mem hs j k
  have heq : (fun z : Space d => z j * off j z k) =
      fun z => z j * z k - e j k * (z j)^2 := by
    funext z
    simp [off, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hbase := (hs.toSecondMoments.mean_raw j k).sub
    ((hs.toSecondMoments.mean_second j).scale (e j k))
  have hval : rawMoment μ j k - e j k * diagonal μ j = 0 := by
    by_cases h : j = k
    · subst k
      simp [e, Landau.Velocity.diagonal, rawMoment]
    · simp [e, h, hs.diagonalized j k h]
  have hzero := (Mean.change_value hbase hval).congr (fun z => (congrFun heq z).symm)
  exact hzero

/-- The transverse centered response is orthogonal, at every pair of
positive times, to a scaled full centered response. The identity is exact
for any two Standard laws: the extra terms are killed by the vanishing
off-diagonal label moments. -/
theorem centered_mixed (E : Experiment d) (hd : 2 ≤ d)
    (hr : Standard ρ) (hs : Standard μ) (j i : Fin d)
    (a s t : ℝ) (ha : 0 < a) (hs' : 0 < s) (ht : 0 < t) :
    Mean (E.P.prod μ)
      (∫ p, sideCentered E ρ j s p i * sideCentered E ρ j t p i ∂E.P.prod μ)
      (fun p => Blur.centered E ρ a s p i * sideCentered E ρ j t p i) := by
  haveI : IsProbabilityMeasure μ := hs.prob
  have hbase : MemLp (fun w : Records d => clockPosition E ρ s (w,0) i) 2 E.P :=
    clock_section_mem E hd hr 0 s hs' i
  have hcoef (k : Fin d) : MemLp (fun w : Records d =>
      (clockPosition E ρ s (w,e k) - clockPosition E ρ s (w,0)) i -
        Real.exp (-2*s) * e k i) 2 E.P :=
    (fixed_side_response_mem E hd hr (e k) s hs' i).sub
      (memLp_const (Real.exp (-2*s) * e k i))
  have hcoefT (k : Fin d) : MemLp (fun w : Records d =>
      (clockPosition E ρ t (w,e k) - clockPosition E ρ t (w,0)) i -
        Real.exp (-2*t) * e k i) 2 E.P :=
    (fixed_side_response_mem E hd hr (e k) t ht i).sub
      (memLp_const (Real.exp (-2*t) * e k i))
  let base (w : Records d) := clockPosition E ρ s (w,0) i
  let bS (w : Records d) :=
    (clockPosition E ρ s (w,e j) - clockPosition E ρ s (w,0)) i -
      Real.exp (-2*s) * e j i
  let bT (k : Fin d) (w : Records d) :=
    (clockPosition E ρ t (w,e k) - clockPosition E ρ t (w,0)) i -
      Real.exp (-2*t) * e k i
  have hA (k : Fin d) : Integrable (fun w => a * base w * bT k w) E.P := by
    simpa [base, bT, mul_assoc] using (hbase.integrable_mul (hcoefT k)).const_mul a
  have hB (k : Fin d) : Integrable (fun w => bS w * bT k w) E.P :=
    (hcoef j).integrable_mul (hcoefT k)
  have hOff (k : Fin d) : Integrable (fun z : Space d => off j z k) μ :=
    (off_mem hs j k).integrable (by norm_num)
  have hAx (k : Fin d) : Integrable (fun z : Space d => z j * off j z k) μ :=
    (hs.toSecondMoments.velocity j).integrable_mul (off_mem hs j k)
  have htermA (k : Fin d) : Integrable (fun p : World d =>
      a * base p.1 * bT k p.1 * off j p.2 k) (E.P.prod μ) :=
    (hA k).mul_prod (hOff k)
  have htermB (k : Fin d) : Integrable (fun p : World d =>
      bS p.1 * bT k p.1 * (p.2 j * off j p.2 k)) (E.P.prod μ) :=
    (hB k).mul_prod (hAx k)
  have hsumA : Integrable (fun p : World d => ∑ k,
      a * base p.1 * bT k p.1 * off j p.2 k) (E.P.prod μ) :=
    integrable_finsetSum _ fun k _ => htermA k
  have hsumB : Integrable (fun p : World d => ∑ k,
      bS p.1 * bT k p.1 * (p.2 j * off j p.2 k)) (E.P.prod μ) :=
    integrable_finsetSum _ fun k _ => htermB k
  have hleft : Integrable (fun p : World d =>
      Blur.centered E ρ a s p i * sideCentered E ρ j t p i) (E.P.prod μ) :=
    (Blur.centered_mem E hd hr hs ha hs' i).integrable_mul
      (sideCentered_mem_general E hd hr hs j i t ht)
  have hright : Integrable (fun p : World d =>
      sideCentered E ρ j s p i * sideCentered E ρ j t p i) (E.P.prod μ) :=
    (sideCentered_mem_general E hd hr hs j i s hs').integrable_mul
      (sideCentered_mem_general E hd hr hs j i t ht)
  have hpoint (p : World d) :
      Blur.centered E ρ a s p i * sideCentered E ρ j t p i -
        sideCentered E ρ j s p i * sideCentered E ρ j t p i =
        (∑ k, a * base p.1 * bT k p.1 * off j p.2 k) +
          ∑ k, bS p.1 * bT k p.1 * (p.2 j * off j p.2 k) := by
    have hdiff : Blur.centered E ρ a s p i - sideCentered E ρ j s p i =
        a * base p.1 + p.2 j * bS p.1 := by
      rw [Blur.centered_split E j i a s ha p]
      dsimp [base, bS]
      ring
    calc
      _ = (Blur.centered E ρ a s p i - sideCentered E ρ j s p i) *
          sideCentered E ρ j t p i := by ring
      _ = (a * base p.1 + p.2 j * bS p.1) *
          sideCentered E ρ j t p i := by rw [hdiff]
      _ = (a * base p.1 + p.2 j * bS p.1) *
          (∑ k, bT k p.1 * off j p.2 k) := by
            rw [sideCentered_decompose E j i t p]
      _ = (∑ k, a * base p.1 * bT k p.1 * off j p.2 k) +
          ∑ k, bS p.1 * bT k p.1 * (p.2 j * off j p.2 k) := by
            calc
              _ = ∑ k, (a * base p.1 + p.2 j * bS p.1) *
                    (bT k p.1 * off j p.2 k) := by simp [Finset.mul_sum]
              _ = ∑ k, (a * base p.1 * bT k p.1 * off j p.2 k +
                    bS p.1 * bT k p.1 * (p.2 j * off j p.2 k)) := by
                  apply Finset.sum_congr rfl
                  intro k hk
                  ring
              _ = _ := by rw [Finset.sum_add_distrib]
  have hAint : (∫ p, ∑ k, a * base p.1 * bT k p.1 * off j p.2 k ∂E.P.prod μ) = 0 := by
    rw [integral_finsetSum _ fun k _ => htermA k]
    apply Finset.sum_eq_zero
    intro k hk
    change (∫ p, (a * base p.1 * bT k p.1) * off j p.2 k ∂E.P.prod μ) = 0
    rw [integral_prod_mul (fun w => a * base w * bT k w) (fun z => off j z k)]
    exact mul_eq_zero_of_right _ (off_mean_zero hs j k).value
  have hBint : (∫ p, ∑ k, bS p.1 * bT k p.1 *
      (p.2 j * off j p.2 k) ∂E.P.prod μ) = 0 := by
    rw [integral_finsetSum _ fun k _ => htermB k]
    apply Finset.sum_eq_zero
    intro k hk
    change (∫ p, (bS p.1 * bT k p.1) * (p.2 j * off j p.2 k) ∂E.P.prod μ) = 0
    rw [integral_prod_mul (fun w => bS w * bT k w)
      (fun z => z j * off j z k)]
    exact mul_eq_zero_of_right _ (axis_off_mean_zero hs j k).value
  have hdiff : (∫ p, Blur.centered E ρ a s p i * sideCentered E ρ j t p i -
      sideCentered E ρ j s p i * sideCentered E ρ j t p i ∂E.P.prod μ) = 0 := by
    rw [integral_congr_ae (ae_of_all _ hpoint), integral_add hsumA hsumB, hAint, hBint]
    simp
  refine ⟨hleft, ?_⟩
  rw [integral_sub hleft hright] at hdiff
  linarith

end Shift

end
end Landau.Sharp
