module
public import Sharp.Trace29TailRaw
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem endSquare_one_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun ω => Real.exp (a*(realEnd B ω)^2)) P := by
  obtain ⟨C,hC,hG⟩ := IsGaussian.exists_integrable_exp_sq (gaussianReal 0 2)
  have hG' : Integrable (fun x : ℝ => Real.exp (C*x^2)) (gaussianReal 0 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using hG
  have hlaw : Measure.map (realEnd B) P = gaussianReal 0 2 := by
    let B' : Fin 1 → ℝ≥0 → Ω → ℝ := fun _ => B
    have h' : IsBrownianReal (B' 0) P := by simpa [B'] using hB
    have h := (realEnd_hasLaw (i := (0 : Fin 1)) (B := B') h').map_eq
    simpa [B'] using h
  have hm : Measurable (fun x : ℝ => Real.exp ((C/2)*x^2)) := by fun_prop
  have hsmall : Integrable (fun x : ℝ => Real.exp ((C/2)*x^2)) (gaussianReal 0 2) := by
    apply hG'.mono' (by fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith [hC]) (sq_nonneg x)
  have hmap := (integrable_map_measure hm.aestronglyMeasurable (realEnd_meas hB)).mp
  rw [← hlaw] at hsmall
  exact ⟨C/2, by linarith, hmap hsmall⟩

theorem endSquare_sum_one_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q : ℕ} {B : Fin q → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hq : 0 < q) :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun ω => Real.exp (a * ∑ i : Fin q,
      (realEnd (B i) ω)^2)) P := by
  classical
  let ai : Fin q → ℝ := fun i => Classical.choose (endSquare_one_exp (hB i))
  have hai : ∀ i, 0 < ai i ∧ Integrable (fun ω => Real.exp (ai i*(realEnd (B i) ω)^2)) P := by
    intro i
    exact Classical.choose_spec (endSquare_one_exp (hB i))
  let A : ℝ := ∑ i : Fin q, 1 / ai i
  let b : ℝ := 1/(1+A)
  let a : ℝ := b/(q:ℝ)
  have hA : 0 ≤ A := by
    dsimp [A]
    apply Finset.sum_nonneg
    intro i hi
    exact (one_div_pos.mpr (hai i).1).le
  have hden : 0 < 1+A := by linarith
  have hb : 0 < b := by dsimp [b]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hb_le : ∀ i, b ≤ ai i := by
    intro i
    have hs : 1/ai i ≤ A := by
      dsimp [A]
      exact Finset.single_le_sum (fun j hj => le_of_lt (one_div_pos.mpr (hai j).1))
        (Finset.mem_univ i)
    have hrec : 1/ai i ≤ 1/b := by
      dsimp [b]
      have hs' : 1/ai i ≤ 1+A := le_trans hs (by linarith)
      field_simp [ne_of_gt (hai i).1, ne_of_gt hden]
      nlinarith
    by_contra hnot
    have hlt : ai i < b := lt_of_not_ge hnot
    have hrev : 1/b < 1/ai i := one_div_lt_one_div_of_lt (hai i).1 hlt
    linarith
  have hcoord : ∀ i, Integrable (fun ω => Real.exp (b*(realEnd (B i) ω)^2)) P := by
    intro i
    have hm2 : Measurable (fun x : ℝ => Real.exp (b*x^2)) := by fun_prop
    have hm : AEMeasurable (fun ω => Real.exp (b*(realEnd (B i) ω)^2)) P :=
      hm2.comp_aemeasurable (realEnd_meas (hB i))
    apply (hai i).2.mono' hm.aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (hb_le i) (sq_nonneg _)
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hsumw : (∑ i : Fin q, 1/(q:ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hqR]
  have hJ : ∀ ω, Real.exp (a*(∑ i : Fin q, (realEnd (B i) ω)^2)) ≤
      ∑ i : Fin q, (1/(q:ℝ))*Real.exp (b*(realEnd (B i) ω)^2) := by
    intro ω
    have hj := convexOn_exp.map_sum_le
      (t := Finset.univ) (w := fun _ : Fin q => 1/(q:ℝ))
      (p := fun i => b*(realEnd (B i) ω)^2)
      (fun i hi => div_nonneg zero_le_one hqR.le) hsumw (fun i hi => Set.mem_univ _)
    have hleft : (∑ i : Fin q, (1/(q:ℝ))*(b*(realEnd (B i) ω)^2)) =
        a*(∑ i : Fin q, (realEnd (B i) ω)^2) := by
      calc
        _ = ∑ i : Fin q, a*(realEnd (B i) ω)^2 := by
          apply Finset.sum_congr rfl
          intro i hi
          dsimp [a,b]
          field_simp [ne_of_gt hqR, ne_of_gt hden]
        _ = _ := by rw [Finset.mul_sum]
    simp only [smul_eq_mul] at hj
    rw [hleft] at hj
    exact hj
  let rhs (ω : Ω) := ∑ i : Fin q,
    (1/(q:ℝ))*Real.exp (b*(realEnd (B i) ω)^2)
  have hRhs : Integrable rhs P := by
    unfold rhs
    apply integrable_finsetSum
    intro i hi
    exact (hcoord i).const_mul (1/(q:ℝ))
  have hv : AEMeasurable (fun ω => fun i : Fin q => (realEnd (B i) ω)^2) P :=
    .of_eval (fun i => (realEnd_meas (hB i)).pow_const 2)
  have hsumMeas : AEMeasurable (fun ω => ∑ i : Fin q, (realEnd (B i) ω)^2) P := by
    have hs : Measurable (fun v : Fin q → ℝ => ∑ i : Fin q, v i) := by fun_prop
    exact hs.comp_aemeasurable hv
  have hm : AEMeasurable
      (fun ω => Real.exp (a*∑ i : Fin q, (realEnd (B i) ω)^2)) P :=
    Real.measurable_exp.comp_aemeasurable (hsumMeas.const_mul a)
  refine ⟨a, ha, ?_⟩
  apply hRhs.mono' hm.aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact hJ ω

end
end Landau.Sharp
