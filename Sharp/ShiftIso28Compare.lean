module
public import Sharp.ShiftIso28
public import Sharp.ShiftEntropy28
public import Sharp.TagRegular
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open Landau.Velocity.Atom
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shift
variable {d : ℕ}

theorem logMix_map {μ ν : Measure (Space d)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : ℝ} (hs : 0 < s)
    {J : Space d ≃ᵐ Space d} (hJ : MeasurePreserving J μ ν)
    (hj : MeasurePreserving J volume volume)
    (hiso : ∀ x y, r2 (J x-J y) = r2 (x-y)) :
    Measure.map J (law (logMix μ 1 s)) = law (logMix ν 1 s) := by
  let : IsProbabilityMeasure (law (logMix μ 1 s)) := prob_logMix (μ := μ) (r := 1) hs
  let : IsProbabilityMeasure (law (logMix ν 1 s)) := prob_logMix (μ := ν) (r := 1) hs
  have hmix (x : Space d) : mix ν 1 s (J x) = mix μ 1 s x := by
    rw [mix, ← hJ.integral_comp' (fun y => kernel 1 s (J x) y), mix]
    apply integral_congr_ae
    filter_upwards with y
    simp only [kernel, gauss, one_smul]
    rw [hiso x y]
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro φ
  rw [J.measurableEmbedding.integral_map φ,
    law_integral (smooth_logMix μ 1 hs) (fun x => φ (J x)),
    law_integral (smooth_logMix ν 1 hs) φ]
  simp_rw [exp_logMix μ 1 hs, exp_logMix ν 1 hs]
  calc
    (∫ x, mix μ 1 s x * φ (J x)) = ∫ x, mix ν 1 s (J x) * φ (J x) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hmix]
    _ = ∫ x, mix ν 1 s x * φ x := by
      exact hj.integral_comp' (fun y => mix ν 1 s y * φ y)

theorem secondMoments_map_iso {μ : Measure (Space d)} [IsProbabilityMeasure μ]
    (hμ : SecondMoments μ)
    {J : Space d ≃ᵐ Space d} (hiso : ∀ x y, r2 (J x-J y) = r2 (x-y)) :
    SecondMoments (Measure.map J μ) := by
  have htotal : Integrable r2 μ := by
    unfold r2
    exact integrable_finsetSum _ fun i _ => (hμ.velocity i).integrable_sq
  have hdom : Integrable (fun x : Space d => 2 * (r2 x+r2 (J 0))) μ :=
    (htotal.add (integrable_const (r2 (J 0)))).const_mul 2
  have hmeas (i : Fin d) : Measurable (fun x : Space d => J x i) :=
    (continuous_apply i).measurable.comp J.measurable
  have hcoord (i : Fin d) : MemLp (fun x : Space d => J x i) 2 μ := by
    apply (memLp_two_iff_integrable_sq (hmeas i).aestronglyMeasurable).2
    apply hdom.mono'
      ((hmeas i).aestronglyMeasurable.pow 2)
    filter_upwards with x
    have hc : (J x i)^2 ≤ r2 (J x) := by
      unfold r2
      exact Finset.single_le_sum (fun j _ => sq_nonneg (J x j)) (Finset.mem_univ i)
    have ht : r2 (J x) ≤ 2 * (r2 (J x-J 0)+r2 (J 0)) := by
      simpa using r2_triangle (J x-J 0) (J 0)
    have heq : 2 * (r2 (J x-J 0)+r2 (J 0)) = 2 * (r2 x+r2 (J 0)) := by
      rw [hiso x 0, sub_zero]
    have ht := ht.trans_eq heq
    change ‖(J x i)^2‖ ≤ 2 * (r2 x+r2 (J 0))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hc.trans ht
  let mp : MeasurePreserving J μ (Measure.map J μ) := ⟨J.measurable, rfl⟩
  refine ⟨fun i => ?_⟩
  have mps : MeasurePreserving J.symm (Measure.map J μ) μ := by
    refine ⟨J.symm.measurable, ?_⟩
    rw [Measure.map_map J.symm.measurable J.measurable,
      show (J.symm ∘ J) = id from funext J.symm_apply_apply, Measure.map_id]
  have hi := (hcoord i).comp_measurePreserving mps
  simpa [Function.comp_def] using hi

theorem smoothed_entropy_compare (hd : 2 ≤ d) {μ ν : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : ℝ} (hs : 0 < s) (hμ : SecondMoments μ) (hν : SecondMoments ν)
    (X Y : Ω → Space d)
    (hX : MeasurePreserving X P (law (logMix μ 1 s)))
    (hY : MeasurePreserving Y P (law (logMix ν 1 s))) :
    Moving.H (law (logMix ν 1 s)) - Moving.H (law (logMix μ 1 s)) ≤
      (∫ w, r2 (X w-Y w) ∂P) / (2*s) + (d:ℝ) *
        Real.sqrt ((∫ w, r2 (X w-Y w) ∂P) / s) := by
  let R : ℝ → Measure (Space d) := fun t => if t = 0 then ν else μ
  let Z : ℝ → Ω → Space d := fun t => if t = 0 then Y else X
  have hprob (t : ℝ) : IsProbabilityMeasure (R t) := by
    by_cases ht : t = 0
    · simpa [R, ht] using (inferInstance : IsProbabilityMeasure ν)
    · simpa [R, ht] using (inferInstance : IsProbabilityMeasure μ)
  have hmom (t : ℝ) : SecondMoments (R t) := by
    by_cases ht : t = 0
    · simpa [R, ht] using hν
    · simpa [R, ht] using hμ
  have hZa : MeasurePreserving (Z 0) P (law (logMix (R 0) 1 s)) := by
    simpa [Z, R] using hY
  have hZb : MeasurePreserving (Z 1) P (law (logMix (R 1) 1 s)) := by
    simpa [Z, R] using hX
  have hdrop := logMix_entropy_drop hd s 0 1 hs hprob hmom Z hZa hZb
  let V : Ω → Space d := fun w => X w-Y w
  let distCost : ℝ := ∫ w, r2 (V w) ∂P
  have hV (i : Fin d) : MemLp (fun w => V w i) 2 P := by
    dsimp [V]
    exact ((hμ.prepared_mix_general 1 hs).velocity i).comp_measurePreserving hX |>.sub
      (((hν.prepared_mix_general 1 hs).velocity i).comp_measurePreserving hY)
  have hR2 : Integrable (fun w => r2 (V w)) P := by
    unfold r2
    exact integrable_finsetSum _ fun i _ => (hV i).integrable_sq
  have hspeed : speedSq P V = distCost := by
    calc
      speedSq P V = ∑ i, ∫ w, (V w i)^2 ∂P := rfl
      _ = ∫ w, ∑ i, (V w i)^2 ∂P := by
        symm
        exact integral_finsetSum _ (fun i _ => (hV i).integrable_sq)
      _ = distCost := by rfl
  have hD_nonneg : 0 ≤ distCost := by
    dsimp [distCost]
    exact integral_nonneg (fun w => r2_nonneg _)
  have hdrop' :
      Moving.H (law (logMix ν 1 s)) - Moving.H (law (logMix μ 1 s)) ≤
        speedSq P V / (2*s) -
          workPair P (logMix ν 1 s) Y V := by
    simpa [R, Z, V, speedSq, workPair] using hdrop
  let u := logMix ν 1 s
  have hprepa : Prepared u := hν.prepared_mix_general 1 hs
  have hscore (i : Fin d) : MemLp (fun w => D i u (Y w)) 2 P :=
    hprepa.score i |>.comp_measurePreserving hY
  have hscoreMean : ∀ i, Mean (law u) (info u i) (fun x => (D i u x)^2) := by
    intro i
    exact ⟨(hprepa.score i).integrable_sq, (energy_eq u (D i u)).symm⟩
  have hcoord (i : Fin d) :
      |∫ w, D i u (Y w) * V w i ∂P| ≤ Real.sqrt (s⁻¹) * Real.sqrt distCost := by
    have hcs := integral_mul_cauchy_schwarz (hscore i) (hV i)
    have hS : ∫ w, (D i u (Y w))^2 ∂P ≤ s⁻¹ := by
      calc
        ∫ w, (D i u (Y w))^2 ∂P = info u i := (hscoreMean i).preserving hY |>.value
        _ ≤ s⁻¹ := hν.info_le_inv s hs i
    have hVle : ∫ w, (V w i)^2 ∂P ≤ distCost := by
      calc
        ∫ w, (V w i)^2 ∂P ≤ ∫ w, r2 (V w) ∂P :=
          integral_mono (hV i).integrable_sq hR2 (fun w => by
            unfold r2
            exact Finset.single_le_sum (fun j _ => sq_nonneg (V w j)) (Finset.mem_univ i))
        _ = distCost := rfl
    exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hS) (Real.sqrt_le_sqrt hVle)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hwork : |workPair P u Y V| ≤ (d:ℝ) * Real.sqrt (distCost/s) := by
    unfold workPair
    calc
      |∑ i, ∫ w, D i u (Y w) * V w i ∂P| ≤
          ∑ i, |∫ w, D i u (Y w) * V w i ∂P| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, Real.sqrt (s⁻¹) * Real.sqrt distCost := by
        apply Finset.sum_le_sum
        intro i hi
        exact hcoord i
      _ = (d:ℝ) * Real.sqrt (distCost/s) := by
        rw [Finset.sum_const, Finset.card_fin]
        have hsqrt : Real.sqrt (s⁻¹) * Real.sqrt distCost = Real.sqrt (distCost/s) := by
          rw [div_eq_mul_inv, Real.sqrt_mul hD_nonneg]
          ring
        rw [hsqrt]
        ring
  have hmain := hdrop'
  rw [hspeed] at hmain
  have hneg : -workPair P u Y V ≤ |workPair P u Y V| := neg_le_abs _
  dsimp [distCost] at hmain ⊢
  linarith

theorem isometric_smoothed_entropy_compare (hd : 2 ≤ d)
    {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : ℝ} (hs : 0 < s) (hμ : SecondMoments μ) (hν : SecondMoments ν)
    {J : Space d ≃ᵐ Space d} (hj : MeasurePreserving J volume volume)
    (hiso : ∀ x y, r2 (J x-J y) = r2 (x-y))
    (X Y : Ω → Space d)
    (hX : MeasurePreserving X P (law (logMix μ 1 s)))
    (hY : MeasurePreserving Y P (law (logMix ν 1 s))) :
    Moving.H (law (logMix ν 1 s)) - Moving.H (law (logMix μ 1 s)) ≤
      (∫ w, r2 (Y w-J (X w)) ∂P) / (2*s) + (d:ℝ) *
        Real.sqrt ((∫ w, r2 (Y w-J (X w)) ∂P) / s) := by
  let μJ : Measure (Space d) := Measure.map J μ
  have hbase : MeasurePreserving J μ μJ := ⟨J.measurable, rfl⟩
  let : IsProbabilityMeasure μJ := by
    constructor
    change Measure.map J μ Set.univ = 1
    rw [Measure.map_apply J.measurable MeasurableSet.univ, preimage_univ,
      measure_univ]
  have hμJ : SecondMoments μJ := by
    simpa [μJ] using secondMoments_map_iso hμ hiso
  have hmap := logMix_map hs hbase hj hiso
  have hJsm : MeasurePreserving J (law (logMix μ 1 s))
      (law (logMix μJ 1 s)) := ⟨J.measurable, hmap⟩
  have hJX : MeasurePreserving (fun w => J (X w)) P (law (logMix μJ 1 s)) := by
    refine ⟨J.measurable.comp hX.measurable, ?_⟩
    change Measure.map (J ∘ X) P = law (logMix μJ 1 s)
    rw [← Measure.map_map J.measurable hX.measurable, hX.map_eq, hmap]
  have hcompare := smoothed_entropy_compare hd hs hμJ hν
    (fun w => J (X w)) Y hJX hY
  have hHinvariant := smooth_iso hs hμ hμJ hbase hj hiso
  have hcost : (∫ w, r2 (J (X w)-Y w) ∂P) =
      ∫ w, r2 (Y w-J (X w)) ∂P := by
    apply integral_congr_ae
    filter_upwards with w
    unfold r2
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Pi.sub_apply]
    ring
  rw [hcost] at hcompare
  linarith

end Shift
end
end Landau.Sharp
