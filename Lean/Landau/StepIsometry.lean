module

public import Landau.DrivingNoise
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Independence.Integration

@[expose] public section

/-! Finite-step Itô isometry for the Brownian drivers. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
open scoped NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {d : ℕ}

def gaussianProduct (τ : ℝ≥0) : Measure (Axis d → ℝ) :=
  Measure.pi (fun _ : Axis d => gaussianReal 0 τ)

private theorem gaussianProduct_prob (τ : ℝ≥0) : IsProbabilityMeasure (gaussianProduct (d := d) τ) := by
  unfold gaussianProduct
  infer_instance

private theorem integral_sq_gaussianReal_zero (τ : ℝ≥0) :
    ∫ x, x ^ 2 ∂gaussianReal (0:ℝ) τ = (τ : ℝ) := by
  have hv := variance_fun_id_gaussianReal (μ := (0:ℝ)) (v := τ)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hv
  simpa using hv

private theorem gaussianProduct_coord_integrable (τ : ℝ≥0) (a : Axis d) :
    Integrable (fun z : Axis d → ℝ => z a) (gaussianProduct (d := d) τ) := by
  have hmom : MemLp id (1:ℝ≥0) (gaussianReal (0:ℝ) τ) := by
    exact (memLp_id_gaussianReal (μ := (0:ℝ)) (v := τ) (2:ℝ≥0)).mono_exponent (by norm_num)
  have hi : Integrable id (gaussianReal (0:ℝ) τ) := memLp_one_iff_integrable.mp hmom
  unfold gaussianProduct
  exact MeasureTheory.integrable_comp_eval
    (μ := fun _ : Axis d => gaussianReal (0:ℝ) τ) (i := a) hi

private theorem gaussianProduct_coord_mean (τ : ℝ≥0) (a : Axis d) :
    ∫ z : Axis d → ℝ, z a ∂gaussianProduct (d := d) τ = 0 := by
  unfold gaussianProduct
  rw [MeasureTheory.integral_eval]
  exact integral_id_gaussianReal

private theorem gaussianProduct_coord_sq (τ : ℝ≥0) (a : Axis d) :
    ∫ z : Axis d → ℝ, (z a) ^ 2 ∂gaussianProduct (d := d) τ = (τ : ℝ) := by
  unfold gaussianProduct
  calc
    ∫ z : Axis d → ℝ, (z a)^2 ∂Measure.pi (fun _ : Axis d => gaussianReal (0:ℝ) τ) =
        ∫ x : ℝ, x^2 ∂gaussianReal (0:ℝ) τ :=
          MeasureTheory.integral_comp_eval
            (μ := fun _ : Axis d => gaussianReal (0:ℝ) τ) (i := a)
            (f := fun x : ℝ => x^2) (by fun_prop)
    _ = (τ:ℝ) := integral_sq_gaussianReal_zero τ

private theorem gaussianProduct_coord_mul (τ : ℝ≥0) (a b : Axis d) (hab : a ≠ b) :
    ∫ z : Axis d → ℝ, z a * z b ∂gaussianProduct (d := d) τ = 0 := by
  let Q := gaussianProduct (d := d) τ
  have hcoord : iIndepFun (fun a (z : Axis d → ℝ) => z a) Q := by
    unfold Q gaussianProduct
    exact iIndepFun_pi (X := fun _ : Axis d => id) (by intro i; exact measurable_id.aemeasurable)
  have hind : (fun z : Axis d → ℝ => z a) ⟂ᵢ[Q] (fun z => z b) := hcoord.indepFun hab
  have hia : Integrable (fun z : Axis d → ℝ => z a) Q := gaussianProduct_coord_integrable τ a
  have hib : Integrable (fun z : Axis d → ℝ => z b) Q := gaussianProduct_coord_integrable τ b
  calc
    ∫ z : Axis d → ℝ, z a * z b ∂gaussianProduct (d := d) τ =
        ∫ z : Axis d → ℝ, z a * z b ∂Q := rfl
    _ = (∫ z : Axis d → ℝ, z a ∂Q) * (∫ z : Axis d → ℝ, z b ∂Q) :=
      hind.integral_bilin hia hib (ContinuousLinearMap.mul ℝ ℝ)
    _ = 0 := by
      rw [show (∫ z : Axis d → ℝ, z a ∂Q) = 0 by
        simpa [Q] using gaussianProduct_coord_mean τ a,
        show (∫ z : Axis d → ℝ, z b ∂Q) = 0 by
        simpa [Q] using gaussianProduct_coord_mean τ b]
      ring

private theorem gaussianProduct_coord_memLp2 (τ : ℝ≥0) (a : Axis d) :
    MemLp (fun z : Axis d → ℝ => z a) (2:ℝ≥0∞) (gaussianProduct (d := d) τ) := by
  let μ : Axis d → Measure ℝ := fun _ => gaussianReal (0:ℝ) τ
  have hcoord : MemLp id (2:ℝ≥0∞) (gaussianReal (0:ℝ) τ) :=
    memLp_id_gaussianReal' (μ := (0:ℝ)) (v := τ) (2:ℝ≥0∞) (by norm_num)
  have h := hcoord.comp_measurePreserving (measurePreserving_eval μ a)
  simpa [gaussianProduct, μ] using h

private theorem gaussianProduct_coord_pair_integrable (τ : ℝ≥0) (a b : Axis d) :
    Integrable (fun z : Axis d → ℝ => z a * z b) (gaussianProduct (d := d) τ) := by
  exact memLp_one_iff_integrable.mp
    ((gaussianProduct_coord_memLp2 τ a).mul (gaussianProduct_coord_memLp2 τ b))

private theorem r2_affine_expansion (y : Space d) (z : Axis d → ℝ)
    (H : Axis d → Space d) :
    r2 (y + ∑ a, z a • H a) =
      r2 y + 2 * ∑ a, z a * (∑ i, y i * H a i) +
        ∑ a, ∑ b, z a * z b * (∑ i, H a i * H b i) := by
  classical
  unfold r2
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hcross : (∑ i, y i * (∑ a, z a * H a i)) =
      ∑ a, z a * (∑ i, y i * H a i) := by
    calc
      ∑ i, y i * (∑ a, z a * H a i) = ∑ i, ∑ a, y i * (z a * H a i) := by
        congr 1
        funext i
        exact Finset.mul_sum _ _ _
      _ = ∑ a, ∑ i, z a * (y i * H a i) := by
        rw [Finset.sum_comm]
        congr 1
        funext a
        congr 1
        funext i
        ring
      _ = ∑ a, z a * (∑ i, y i * H a i) := by
        congr 1
        funext a
        exact (Finset.mul_sum _ _ _).symm
  have hnoise : (∑ i, (∑ a, z a * H a i)^2) =
      ∑ a, ∑ b, z a * z b * (∑ i, H a i * H b i) := by
    calc
      ∑ i, (∑ a, z a * H a i)^2 =
          ∑ i, ∑ a, ∑ b, (z a * H a i) * (z b * H b i) := by
        congr 1
        funext i
        rw [pow_two, Fintype.sum_mul_sum]
      _ = ∑ a, ∑ b, ∑ i, (z a * H a i) * (z b * H b i) := by
        rw [Finset.sum_comm]
        congr 1
        funext a
        rw [Finset.sum_comm]
      _ = ∑ a, ∑ b, ∑ i, z a * z b * (H a i * H b i) := by
        congr 1
        funext a
        congr 1
        funext b
        congr 1
        funext i
        ring
      _ = ∑ a, ∑ b, z a * z b * (∑ i, H a i * H b i) := by
        congr 1
        funext a
        congr 1
        funext b
        exact (Finset.mul_sum _ _ _).symm
  calc
    ∑ i, (y i + ∑ a, z a * H a i)^2 =
        ∑ i, (y i^2 + 2 * (y i * (∑ a, z a * H a i)) +
          (∑ a, z a * H a i)^2) := by
      congr 1
      funext i
      ring
    _ = ∑ i, y i^2 + 2 * (∑ i, y i * (∑ a, z a * H a i)) +
        ∑ i, (∑ a, z a * H a i)^2 := by
      simp only [Finset.sum_add_distrib]
      rw [← Finset.mul_sum]
    _ = ∑ i, y i^2 + 2 * ∑ a, z a * (∑ i, y i * H a i) +
        ∑ a, ∑ b, z a * z b * (∑ i, H a i * H b i) := by rw [hcross,hnoise]

private def stepCrossCoeff (u : Space d × (Axis d → Space d)) (a : Axis d) : ℝ :=
  ∑ i, u.1 i * u.2 a i

private def stepQuadCoeff (u : Space d × (Axis d → Space d))
    (a b : Axis d) : ℝ := ∑ i, u.2 a i * u.2 b i

private theorem integrable_mul_of_memLp_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f (2:ℝ≥0∞) P) (hg : MemLp g (2:ℝ≥0∞) P) :
    Integrable (fun w => f w * g w) P := by
  exact memLp_one_iff_integrable.mp (hf.mul hg)

theorem independent_step_square
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Axis d → ℝ} {Y : Ω → Space d} {H : Axis d → Ω → Space d}
    {τ : ℝ≥0}
    (hZ : Measurable Z) (hH : ∀ a, Measurable (H a))
    (hlaw : P.map Z = gaussianProduct (d := d) τ)
    (hind : Z ⟂ᵢ[P] (fun w => (Y w, fun a => H a w)))
    (hYsq : Square P Y) (hHsq : ∀ a, Square P (H a)) :
    @Square d Ω m P (fun w : Ω => Y w + ∑ a : Axis d, Z w a • H a w) := by
  classical
  have hZsq : ∀ a, MemLp (fun w => Z w a) (2:ℝ≥0∞) P := by
    intro a
    have hmap : MemLp (fun z : Axis d → ℝ => z a) (2:ℝ≥0∞) (P.map Z) := by
      rw [hlaw]
      exact gaussianProduct_coord_memLp2 τ a
    exact hmap.comp_of_map hZ.aemeasurable
  have hterm : ∀ a, Square P (fun w => Z w a • H a w) := by
    intro a i
    have hza : Integrable (fun w => (Z w a)^2) P :=
      (memLp_two_iff_integrable_sq (hZsq a).aestronglyMeasurable).1 (hZsq a)
    have hha : Integrable (fun w => (H a w i)^2) P :=
      (memLp_two_iff_integrable_sq (hHsq a i).aestronglyMeasurable).1 (hHsq a i)
    have hφ : Measurable (fun z : Axis d → ℝ => (z a)^2) :=
      (measurable_pi_apply a).pow_const 2
    have hψ : Measurable (fun u : Space d × (Axis d → Space d) => (u.2 a i)^2) :=
      ((measurable_pi_apply i).comp ((measurable_pi_apply a).comp measurable_snd)).pow_const 2
    have hind' : (fun w => (Z w a)^2) ⟂ᵢ[P] (fun w => (H a w i)^2) := by
      simpa [Function.comp_def] using hind.comp hφ hψ
    have hp : Integrable (fun w => (Z w a)^2 * (H a w i)^2) P :=
      hind'.integrable_mul hza hha
    have hmprod : Measurable (fun w => Z w a * H a w i) :=
      (measurable_pi_apply a).comp hZ |>.mul ((measurable_pi_apply i).comp (hH a))
    have hp' : MemLp (fun w => Z w a * H a w i) (2:ℝ≥0∞) P := by
      apply (memLp_two_iff_integrable_sq hmprod.aestronglyMeasurable).2
      convert hp using 1
      ext w
      ring
    simpa [Pi.smul_apply, smul_eq_mul] using hp'
  have hnoise : @Square d Ω m P (fun w : Ω => ∑ a : Axis d, Z w a • H a w) := by
    simpa using Square.finSum (P := P) (s := (Finset.univ : Finset (Axis d)))
      (fun a ha => hterm a)
  exact hYsq.add hnoise

theorem independent_step_isometry
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Axis d → ℝ} {Y : Ω → Space d} {H : Axis d → Ω → Space d}
    {τ : ℝ≥0}
    (hZ : Measurable Z) (hY : Measurable Y) (hH : ∀ a, Measurable (H a))
    (hlaw : P.map Z = gaussianProduct (d := d) τ)
    (hind : Z ⟂ᵢ[P] (fun w => (Y w, fun a => H a w)))
    (hYsq : Square P Y) (hHsq : ∀ a, Square P (H a)) :
    Square P (fun w => Y w + ∑ a : Axis d, Z w a • H a w) ∧
      (∫ w, r2 (Y w + ∑ a : Axis d, Z w a • H a w) ∂P) =
        (∫ w, r2 (Y w) ∂P) + (τ:ℝ) * ∑ a, ∫ w, r2 (H a w) ∂P := by
  classical
  let U : Ω → Space d × (Axis d → Space d) := fun w => (Y w, fun a => H a w)
  have hU : Measurable U := by
    apply hY.prodMk
    exact Measurable.of_eval fun a => hH a
  have hZsq : ∀ a, MemLp (fun w => Z w a) (2:ℝ≥0∞) P := by
    intro a
    have hmap : MemLp (fun z : Axis d → ℝ => z a) (2:ℝ≥0∞) (P.map Z) := by
      rw [hlaw]
      exact gaussianProduct_coord_memLp2 τ a
    exact hmap.comp_of_map hZ.aemeasurable
  have hZint (a : Axis d) : Integrable (fun w => Z w a) P :=
    memLp_one_iff_integrable.mp ((hZsq a).mono_exponent (by norm_num))
  have hZpairInt (a b : Axis d) : Integrable (fun w => Z w a * Z w b) P :=
    integrable_mul_of_memLp_two (hZsq a) (hZsq b)
  have hcrossCoeffInt (a : Axis d) :
      Integrable (fun w => stepCrossCoeff (U w) a) P := by
    change Integrable (fun w => ∑ i, Y w i * H a w i) P
    apply integrable_finsetSum
    intro i hi
    exact integrable_mul_of_memLp_two (hYsq i) (hHsq a i)
  have hquadCoeffInt (a b : Axis d) :
      Integrable (fun w => stepQuadCoeff (U w) a b) P := by
    change Integrable (fun w => ∑ i, H a w i * H b w i) P
    apply integrable_finsetSum
    intro i hi
    exact integrable_mul_of_memLp_two (hHsq a i) (hHsq b i)
  have hZcoordMeas (a : Axis d) : Measurable (fun w => Z w a) :=
    (measurable_pi_apply a).comp hZ
  have hZpairMeas (a b : Axis d) :
      Measurable (fun z : Axis d → ℝ => z a * z b) :=
    (measurable_pi_apply a).mul (measurable_pi_apply b)
  have hcrossCoeffBaseMeas (a : Axis d) :
      Measurable (fun u : Space d × (Axis d → Space d) => stepCrossCoeff u a) := by
    unfold stepCrossCoeff
    apply Finset.measurable_sum
    intro i hi
    exact ((measurable_pi_apply i).comp measurable_fst).mul
      ((measurable_pi_apply i).comp ((measurable_pi_apply a).comp measurable_snd))
  have hquadCoeffBaseMeas (a b : Axis d) :
      Measurable (fun u : Space d × (Axis d → Space d) => stepQuadCoeff u a b) := by
    unfold stepQuadCoeff
    apply Finset.measurable_sum
    intro i hi
    have ha : Measurable (fun u : Space d × (Axis d → Space d) => u.2 a i) :=
      (measurable_pi_apply i).comp ((measurable_pi_apply a).comp measurable_snd)
    have hb : Measurable (fun u : Space d × (Axis d → Space d) => u.2 b i) :=
      (measurable_pi_apply i).comp ((measurable_pi_apply b).comp measurable_snd)
    exact ha.mul hb
  have hcrossCoeffMeas (a : Axis d) :
      Measurable (fun w => stepCrossCoeff (U w) a) := by
    exact (hcrossCoeffBaseMeas a).comp hU
  have hquadCoeffMeas (a b : Axis d) :
      Measurable (fun w => stepQuadCoeff (U w) a b) := by
    exact (hquadCoeffBaseMeas a b).comp hU
  have hcrossTermInt (a : Axis d) :
      Integrable (fun w => Z w a * stepCrossCoeff (U w) a) P := by
    have hi : (fun w => Z w a) ⟂ᵢ[P] (fun w => stepCrossCoeff (U w) a) := by
      simpa [Function.comp_def] using hind.comp (measurable_pi_apply a) (hcrossCoeffBaseMeas a)
    exact hi.integrable_mul (hZint a) (hcrossCoeffInt a)
  have hnoiseTermInt (a b : Axis d) :
      Integrable (fun w => (Z w a * Z w b) * stepQuadCoeff (U w) a b) P := by
    have hi : (fun w => Z w a * Z w b) ⟂ᵢ[P]
        (fun w => stepQuadCoeff (U w) a b) := by
        simpa [Function.comp_def] using hind.comp
          (hZpairMeas a b) (hquadCoeffBaseMeas a b)
    exact hi.integrable_mul (hZpairInt a b) (hquadCoeffInt a b)
  have hCrossAll : Integrable
      (fun w => ∑ a : Axis d, Z w a * stepCrossCoeff (U w) a) P := by
    apply integrable_finsetSum
    intro a ha
    exact hcrossTermInt a
  have hNoiseInner (a : Axis d) : Integrable
      (fun w => ∑ b : Axis d, (Z w a * Z w b) * stepQuadCoeff (U w) a b) P := by
    apply integrable_finsetSum
    intro b hb
    exact hnoiseTermInt a b
  have hNoiseAll : Integrable
      (fun w => ∑ a : Axis d, ∑ b : Axis d,
        (Z w a * Z w b) * stepQuadCoeff (U w) a b) P := by
    apply integrable_finsetSum
    intro a ha
    exact hNoiseInner a
  have hcrossFactor (a : Axis d) :
      (∫ w, Z w a * stepCrossCoeff (U w) a ∂P) =
        (∫ w, Z w a ∂P) * (∫ w, stepCrossCoeff (U w) a ∂P) := by
    have hi : (fun w => Z w a) ⟂ᵢ[P] (fun w => stepCrossCoeff (U w) a) := by
      simpa [Function.comp_def] using hind.comp (measurable_pi_apply a) (hcrossCoeffBaseMeas a)
    exact hi.integral_mul_eq_mul_integral
      ((measurable_pi_apply a).comp hZ).aestronglyMeasurable
      (hcrossCoeffMeas a).aestronglyMeasurable
  have hnoiseFactor (a b : Axis d) :
      (∫ w, (Z w a * Z w b) * stepQuadCoeff (U w) a b ∂P) =
        (∫ w, Z w a * Z w b ∂P) * (∫ w, stepQuadCoeff (U w) a b ∂P) := by
    have hi : (fun w => Z w a * Z w b) ⟂ᵢ[P]
        (fun w => stepQuadCoeff (U w) a b) := by
      simpa [Function.comp_def] using hind.comp
        (hZpairMeas a b) (hquadCoeffBaseMeas a b)
    exact hi.integral_mul_eq_mul_integral
      (hZpairMeas a b |>.comp hZ).aestronglyMeasurable
      (hquadCoeffMeas a b).aestronglyMeasurable
  have hZmean (a : Axis d) : (∫ w, Z w a ∂P) = 0 := by
    have hf : AEStronglyMeasurable (fun z : Axis d → ℝ => z a) (P.map Z) := by
      rw [hlaw]
      exact (gaussianProduct_coord_integrable τ a).aestronglyMeasurable
    rw [← integral_map hZ.aemeasurable hf, hlaw]
    exact gaussianProduct_coord_mean τ a
  have hZpair (a b : Axis d) :
      (∫ w, Z w a * Z w b ∂P) = if a = b then (τ:ℝ) else 0 := by
    by_cases hab : a = b
    · subst b
      have hf : AEStronglyMeasurable (fun z : Axis d → ℝ => (z a)^2) (P.map Z) := by
        rw [hlaw]
        exact ((measurable_pi_apply a).pow_const 2).aestronglyMeasurable
      rw [show (fun w => Z w a * Z w a) = fun w => (Z w a)^2 by funext w; ring]
      rw [← integral_map hZ.aemeasurable hf, hlaw]
      simpa using gaussianProduct_coord_sq τ a
    · have hf : AEStronglyMeasurable
          (fun z : Axis d → ℝ => z a * z b) (P.map Z) := by
        rw [hlaw]
        exact hZpairMeas a b |>.aestronglyMeasurable
      rw [← integral_map hZ.aemeasurable hf, hlaw]
      simp [hab, gaussianProduct_coord_mul τ a b hab]
  have hquadDiag (a : Axis d) :
      (∫ w, stepQuadCoeff (U w) a a ∂P) = (∫ w, r2 (H a w) ∂P) := by
    apply integral_congr_ae
    exact ae_of_all P (fun w => by simp [stepQuadCoeff, r2, U, pow_two])
  have hCrossExpectation :
      (∫ w, ∑ a : Axis d, Z w a * stepCrossCoeff (U w) a ∂P) = 0 := by
    rw [integral_finsetSum _ (fun a _ => hcrossTermInt a)]
    apply Finset.sum_eq_zero
    intro a ha
    rw [hcrossFactor a, hZmean a]
    ring
  have hNoiseExpectation :
      (∫ w, ∑ a : Axis d, ∑ b : Axis d,
        (Z w a * Z w b) * stepQuadCoeff (U w) a b ∂P) =
          (τ:ℝ) * ∑ a : Axis d, ∫ w, r2 (H a w) ∂P := by
    calc
      ∫ w, ∑ a : Axis d, ∑ b : Axis d,
          (Z w a * Z w b) * stepQuadCoeff (U w) a b ∂P =
          ∑ a : Axis d, ∫ w, ∑ b : Axis d,
            (Z w a * Z w b) * stepQuadCoeff (U w) a b ∂P :=
        integral_finsetSum _ (fun a _ => hNoiseInner a)
      _ = ∑ a : Axis d, ∑ b : Axis d,
          (∫ w, Z w a * Z w b ∂P) * (∫ w, stepQuadCoeff (U w) a b ∂P) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [integral_finsetSum _ (fun b _ => hnoiseTermInt a b)]
        apply Finset.sum_congr rfl
        intro b hb
        exact hnoiseFactor a b
      _ = ∑ a : Axis d, (τ:ℝ) * (∫ w, stepQuadCoeff (U w) a a ∂P) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_eq_single a]
        · rw [hZpair a a]
          simp
        · intro b hb hba
          rw [hZpair a b]
          simp [hba.symm]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ a))
      _ = (τ:ℝ) * ∑ a : Axis d, ∫ w, r2 (H a w) ∂P := by
        simp_rw [hquadDiag]
        rw [← Finset.mul_sum]
  have hout := independent_step_square hZ hH hlaw hind hYsq hHsq
  have hYint : Integrable (fun w => r2 (Y w)) P := hYsq.int
  have hCrossScaled : Integrable
      (fun w => 2 * (∑ a : Axis d, Z w a * stepCrossCoeff (U w) a)) P := by
    simpa [mul_comm] using hCrossAll.const_mul 2
  have hMiddle : Integrable
      (fun w => 2 * (∑ a : Axis d, Z w a * stepCrossCoeff (U w) a) +
        ∑ a : Axis d, ∑ b : Axis d,
          (Z w a * Z w b) * stepQuadCoeff (U w) a b) P := hCrossScaled.add hNoiseAll
  have hpoint (w : Ω) :
      r2 (Y w + ∑ a : Axis d, Z w a • H a w) =
        r2 (Y w) + (2 * (∑ a : Axis d, Z w a * stepCrossCoeff (U w) a) +
          ∑ a : Axis d, ∑ b : Axis d,
            (Z w a * Z w b) * stepQuadCoeff (U w) a b) := by
    simpa [U, stepCrossCoeff, stepQuadCoeff, smul_eq_mul, add_assoc] using
      r2_affine_expansion (Y w) (fun a => Z w a) (fun a => H a w)
  refine ⟨hout, ?_⟩
  calc
    (∫ w, r2 (Y w + ∑ a : Axis d, Z w a • H a w) ∂P) =
        ∫ w, r2 (Y w) + (2 * (∑ a : Axis d, Z w a * stepCrossCoeff (U w) a) +
          ∑ a : Axis d, ∑ b : Axis d,
            (Z w a * Z w b) * stepQuadCoeff (U w) a b) ∂P := by
      apply integral_congr_ae
      exact ae_of_all P hpoint
    _ = (∫ w, r2 (Y w) ∂P) +
        2 * (∫ w, ∑ a : Axis d, Z w a * stepCrossCoeff (U w) a ∂P) +
        (∫ w, ∑ a : Axis d, ∑ b : Axis d,
          (Z w a * Z w b) * stepQuadCoeff (U w) a b ∂P) := by
      rw [integral_add hYint hMiddle, integral_add hCrossScaled hNoiseAll]
      rw [integral_const_mul]
      ring
    _ = (∫ w, r2 (Y w) ∂P) + (τ:ℝ) * ∑ a : Axis d, ∫ w, r2 (H a w) ∂P := by
      rw [hCrossExpectation, hNoiseExpectation]
      ring

theorem one_step_isometry
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ m} {B : Axis d → ℝ → Ω → ℝ}
    (h : StandardDrivers P F B) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {Y : Ω → Space d} {H : Axis d → Ω → Space d}
    (hY : Measurable[F s] Y)
    (hH : ∀ a, Measurable[F s] (H a) ∧ Square P (H a))
    (hYsq : Square P Y) :
    Square P (fun w => Y w + ∑ a : Axis d, brownStep B s t w a • H a w) ∧
      (∫ w, r2 (Y w + ∑ a : Axis d, brownStep B s t w a • H a w) ∂P) =
        (∫ w, r2 (Y w) ∂P) + (t-s) * ∑ a, ∫ w, r2 (H a w) ∂P := by
  classical
  have hZmeas : Measurable (brownStep B s t) := by
    apply Measurable.of_eval
    intro a
    have hBs : Measurable[F t] (B a s) := (h.adapted a s).mono (F.mono hst) le_rfl
    have hBt : Measurable[F t] (B a t) := h.adapted a t
    exact (hBt.sub hBs).mono (F.le t) le_rfl
  have hHvec : Measurable[F s] (fun w => fun a => H a w) := by
    let _ : MeasurableSpace Ω := F s
    exact Measurable.of_eval fun a => (hH a).1
  let U : Ω → Space d × (Axis d → Space d) := fun w => (Y w, fun a => H a w)
  have hU : Measurable[F s] U := by
    exact hY.prodMk hHvec
  have hPast : Indep (MeasurableSpace.comap (brownStep B s t) inferInstance)
      (MeasurableSpace.comap U inferInstance) P :=
    indep_of_indep_of_le_right (h.past s t hs hst) hU.comap_le
  have hind : brownStep B s t ⟂ᵢ[P] U :=
    (IndepFun_iff_Indep (brownStep B s t) U P).2 hPast
  have hlaw : P.map (brownStep B s t) =
      gaussianProduct (d := d) (Real.toNNReal (t-s)) := by
    simpa [gaussianProduct] using h.increments s t hs hst
  have hYmeas : Measurable Y := hY.mono (F.le s) le_rfl
  have hHmeas : ∀ a, Measurable (H a) := fun a => (hH a).1.mono (F.le s) le_rfl
  have hbase := independent_step_isometry hZmeas hYmeas hHmeas hlaw hind hYsq
    (fun a => (hH a).2)
  refine ⟨hbase.1, ?_⟩
  simpa only [Real.coe_toNNReal (t-s) (sub_nonneg.mpr hst)] using hbase.2

def partitionStepSum {Ω : Type} (B : Axis d → ℝ → Ω → ℝ)
    (π : ℕ → ℝ) (H : ℕ → Axis d → Ω → Space d) (n : ℕ) (w : Ω) : Space d :=
  ∑ i ∈ Finset.range n, ∑ a : Axis d,
    brownStep B (π i) (π (i+1)) w a • H i a w

private theorem partitionStepSum_succ {Ω : Type} (B : Axis d → ℝ → Ω → ℝ)
    (π : ℕ → ℝ) (H : ℕ → Axis d → Ω → Space d) (n : ℕ) (w : Ω) :
    partitionStepSum B π H (Nat.succ n) w = partitionStepSum B π H n w +
      ∑ a : Axis d, brownStep B (π n) (π (n+1)) w a • H n a w := by
  simp [partitionStepSum, Finset.sum_range_succ]

private theorem partitionStepSum_measurable
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ m}
    {B : Axis d → ℝ → Ω → ℝ} (h : StandardDrivers P F B)
    (π : ℕ → ℝ) (H : ℕ → Axis d → Ω → Space d) (N n : ℕ)
    (hπ : Monotone π)
    (hH : ∀ i < N, ∀ a, Measurable[F (π i)] (H i a) ∧ Square P (H i a))
    (hn : n ≤ N) : Measurable[F (π n)] (partitionStepSum B π H n) := by
  classical
  unfold partitionStepSum
  refine Finset.measurable_sum _ fun i hi => ?_
  have hin : i < n := Finset.mem_range.mp hi
  have hiN : i < N := lt_of_lt_of_le hin hn
  refine Finset.measurable_sum _ fun a ha => ?_
  have htime₁ : π i ≤ π n := hπ hin.le
  have htime₂ : π (i+1) ≤ π n := hπ (by omega)
  have hB₀ : Measurable[F (π n)] (B a (π i)) :=
    (h.adapted a (π i)).mono (F.mono htime₁) le_rfl
  have hB₁ : Measurable[F (π n)] (B a (π (i+1))) :=
    (h.adapted a (π (i+1))).mono (F.mono htime₂) le_rfl
  have hZ : Measurable[F (π n)] (fun w => brownStep B (π i) (π (i+1)) w a) := by
    change Measurable[F (π n)] (fun w => B a (π (i+1)) w - B a (π i) w)
    exact hB₁.sub hB₀
  have hHa : Measurable[F (π n)] (H i a) :=
    (hH i hiN a).1.mono (F.mono htime₁) le_rfl
  exact hZ.smul hHa

theorem partition_isometry
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ m} {B : Axis d → ℝ → Ω → ℝ}
    (h : StandardDrivers P F B) (π : ℕ → ℝ) (N : ℕ)
    (hπ : Monotone π) (h0 : 0 ≤ π 0)
    (H : ℕ → Axis d → Ω → Space d)
    (hH : ∀ i < N, ∀ a, Measurable[F (π i)] (H i a) ∧ Square P (H i a)) :
    Square P (partitionStepSum B π H N) ∧
      (∫ w, r2 (partitionStepSum B π H N w) ∂P) =
        ∑ i ∈ Finset.range N, (π (i+1)-π i) * ∑ a : Axis d,
          ∫ w, r2 (H i a w) ∂P := by
  induction N with
  | zero =>
      refine ⟨Square.const 0, ?_⟩
      simp [partitionStepSum, r2]
  | succ N ih =>
      have hHprev : ∀ i < N, ∀ a,
          Measurable[F (π i)] (H i a) ∧ Square P (H i a) := by
        intro i hi a
        exact hH i (by omega) a
      have hprev := ih hHprev
      have hs : 0 ≤ π N := h0.trans (hπ (Nat.zero_le N))
      have hstep := one_step_isometry h hs (hπ (Nat.le_succ N))
        (partitionStepSum_measurable h π H N N hπ hHprev le_rfl)
        (fun a => hH N (by omega) a) hprev.1
      have hsum : partitionStepSum B π H (N+1) = fun w =>
          partitionStepSum B π H N w +
            ∑ a : Axis d, brownStep B (π N) (π (N+1)) w a • H N a w := by
        funext w
        exact partitionStepSum_succ B π H N w
      refine ⟨?_, ?_⟩
      · rw [hsum]
        exact hstep.1
      · calc
          (∫ w, r2 (partitionStepSum B π H (N+1) w) ∂P) =
              (∫ w, r2 (partitionStepSum B π H N w) ∂P) +
                (π (N+1)-π N) * ∑ a : Axis d, ∫ w, r2 (H N a w) ∂P := by
            rw [hsum]
            exact hstep.2
          _ = ∑ i ∈ Finset.range (N+1),
                (π (i+1)-π i) * ∑ a : Axis d, ∫ w, r2 (H i a w) ∂P := by
            rw [hprev.2, Finset.sum_range_succ]

end
end Landau.Velocity.Walk
