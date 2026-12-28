module
public import Sharp.MovingDensity28
public import Sharp.JointEntropy
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Moving

variable {q : ℕ}

def coordinateSplit (j : Fin (q+1)) : Space (q+1) ≃ᵐ Space q × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q+1) => ℝ) j).trans
    MeasurableEquiv.prodComm

theorem coordinateSplit_apply (j : Fin (q+1)) (x : Space (q+1)) :
    coordinateSplit j x = (fun i : Fin q => x (j.succAbove i), x j) := by
  rfl

theorem coordinateSplit_measurePreserving (j : Fin (q+1)) :
    MeasurePreserving (coordinateSplit j) (volume : Measure (Space (q+1)))
      ((volume : Measure (Space q)).prod (volume : Measure ℝ)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q+1) => ℝ) j
  have hp : MeasurePreserving e (volume : Measure (Space (q+1)))
      ((volume : Measure ℝ).prod (volume : Measure (Space q))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (q+1) => ℝ) j
  change MeasurePreserving (MeasurableEquiv.prodComm ∘ e)
    (volume : Measure (Space (q+1))) _
  exact (MeasureTheory.Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Space q)))).comp hp

/-- Fiberwise translation by a measurable function leaves product Lebesgue
measure unchanged. -/
theorem moving_shift_measurePreserving (g : Space q → ℝ) (hg : Measurable g) :
    MeasurePreserving (fun p : Space q × ℝ => (p.1, p.2 + g p.1))
      ((volume : Measure (Space q)).prod (volume : Measure ℝ))
      ((volume : Measure (Space q)).prod (volume : Measure ℝ)) := by
  have hm : Measurable (Function.uncurry (fun w : Space q => fun z : ℝ => z + g w)) := by
    fun_prop
  exact (MeasurePreserving.id (volume : Measure (Space q))).skew_product hm
    (ae_of_all _ fun w => by simpa [add_comm] using (measurePreserving_add_left (volume : Measure ℝ) (g w)).map_eq)

def movingScale (A B : ℝ) (p : Space q × ℝ) : Space q × ℝ :=
  (fun i => p.1 i / A, p.2 / B)

def movingScaleW (A : ℝ) (w : Space q) : Space q := fun i => w i / A

def movingScaleR (B : ℝ) (z : ℝ) : ℝ := z / B

theorem movingScale_volume_map {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Measure.map (movingScale (q := q) A B) ((volume : Measure (Space q)).prod (volume : Measure ℝ)) =
      ENNReal.ofReal ((A ^ q) * B) • ((volume : Measure (Space q)).prod (volume : Measure ℝ)) := by
  let M : Matrix (Fin q) (Fin q) ℝ := Matrix.diagonal (fun _ => A⁻¹)
  have hdet : Matrix.det M = (A⁻¹)^q := by
    simp [M, Matrix.det_diagonal, Finset.prod_const, Fintype.card_fin]
  have hdetne : Matrix.det M ≠ 0 := by
    rw [hdet]
    exact pow_ne_zero _ (inv_ne_zero hA.ne')
  have hmat := Real.map_matrix_volume_pi_eq_smul_volume_pi hdetne
  have hmat_eq : (M.mulVecLin : Space q → Space q) = movingScaleW A := by
    funext w
    ext i
    simp [M, movingScaleW, Matrix.mulVec_diagonal, div_eq_mul_inv, mul_comm]
  have hcoef : |(A⁻¹)^q|⁻¹ = A^q := by
    rw [abs_of_pos (pow_pos (inv_pos.mpr hA) _), inv_pow, inv_inv]
  have hW : Measure.map (movingScaleW A) (volume : Measure (Space q)) =
      ENNReal.ofReal (A^q) • volume := by
    rw [← hmat_eq, hmat, hdet, abs_inv, hcoef]
  have hR : Measure.map (movingScaleR B) (volume : Measure ℝ) =
      ENNReal.ofReal B • volume := by
    have h := Real.map_volume_mul_left (inv_ne_zero hB.ne')
    have heq : movingScaleR B = fun z => B⁻¹ * z := by
      funext z
      simp [movingScaleR, div_eq_mul_inv, mul_comm]
    rw [heq]
    simpa [abs_of_pos hB] using h
  have hprod := Measure.map_prod_map (μa := (volume : Measure (Space q)))
    (μc := (volume : Measure ℝ)) (f := movingScaleW A) (g := movingScaleR B)
    (by unfold movingScaleW; fun_prop) (by unfold movingScaleR; fun_prop)
  have hscale : movingScale (q := q) A B = Prod.map (movingScaleW (q := q) A) (movingScaleR B) := by
    funext p
    cases p with
    | mk w z => rfl
  rw [show movingScale (q := q) A B = Prod.map (movingScaleW (q := q) A) (movingScaleR B) from hscale,
    ← hprod, hW, hR, Measure.prod_smul_right, Measure.prod_smul_left, smul_smul]
  congr 1
  calc
    ENNReal.ofReal B * ENNReal.ofReal (A ^ q) = ENNReal.ofReal (B * A ^ q) :=
      (ENNReal.ofReal_mul (by positivity : 0 ≤ B)).symm
    _ = ENNReal.ofReal (A ^ q * B) := by congr 1; ring
def movingShift (g : Space q → ℝ) (p : Space q × ℝ) : Space q × ℝ :=
  (p.1, p.2 + g p.1)

def shear (j : Fin (q+1)) (A B : ℝ) (g : Space q → ℝ)
    (x : Space (q+1)) : Space q × ℝ :=
  movingScale A B (movingShift g (coordinateSplit j x))
theorem shear_measurePreserving_volume {j : Fin (q+1)} {A B : ℝ} {g : Space q → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hg : Measurable g) :
    Measure.map (shear j A B g) (volume : Measure (Space (q+1))) =
      ENNReal.ofReal ((A ^ q) * B) • ((volume : Measure (Space q)).prod (volume : Measure ℝ)) := by
  have hs : MeasurePreserving (coordinateSplit j) (volume : Measure (Space (q+1)))
      ((volume : Measure (Space q)).prod (volume : Measure ℝ)) :=
    coordinateSplit_measurePreserving j
  have ht : MeasurePreserving (movingShift g)
      ((volume : Measure (Space q)).prod (volume : Measure ℝ))
      ((volume : Measure (Space q)).prod (volume : Measure ℝ)) :=
    moving_shift_measurePreserving g hg
  have hc : Measurable (movingScale (q := q) A B) := by
    unfold movingScale
    fun_prop
  have hsmeas : Measurable (coordinateSplit j) := (coordinateSplit j).measurable
  have htmeas : Measurable (movingShift g) := by
    unfold movingShift
    fun_prop
  calc
    Measure.map (shear j A B g) volume =
        Measure.map (movingScale (q := q) A B)
          (Measure.map (movingShift g) (Measure.map (coordinateSplit j) volume)) := by
      change Measure.map ((movingScale (q := q) A B ∘ movingShift g) ∘ coordinateSplit j) volume = _
      calc
        Measure.map ((movingScale (q := q) A B ∘ movingShift g) ∘ coordinateSplit j) volume =
            Measure.map (movingScale (q := q) A B ∘ movingShift g)
              (Measure.map (coordinateSplit j) volume) :=
          (Measure.map_map (hc.comp htmeas) hsmeas).symm
        _ = Measure.map (movingScale (q := q) A B)
              (Measure.map (movingShift g) (Measure.map (coordinateSplit j) volume)) :=
          (Measure.map_map hc htmeas).symm
    _ = ENNReal.ofReal ((A ^ q) * B) • ((volume : Measure (Space q)).prod (volume : Measure ℝ)) := by
      rw [hs.map_eq, ht.map_eq, movingScale_volume_map hA hB]

theorem shear_apply (j : Fin (q+1)) (A B : ℝ) (g : Space q → ℝ)
    (x : Space (q+1)) :
    shear j A B g x =
      (fun i : Fin q => x (j.succAbove i) / A,
        (x j + g (fun i : Fin q => x (j.succAbove i))) / B) := by
  rw [shear, movingScale, coordinateSplit_apply]
  simp [movingShift]

def movingShiftEquiv (g : Space q → ℝ) (hg : Measurable g) :
    Space q × ℝ ≃ᵐ Space q × ℝ where
  toEquiv :=
    { toFun := movingShift g
      invFun := fun p => (p.1, p.2 - g p.1)
      left_inv := by intro p; ext <;> simp [movingShift]
      right_inv := by intro p; ext <;> simp [movingShift] }
  measurable_toFun := by change Measurable (movingShift g); unfold movingShift; fun_prop
  measurable_invFun := by change Measurable (fun p : Space q × ℝ => (p.1, p.2 - g p.1)); fun_prop

def movingScaleEquiv (A B : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) :
    Space q × ℝ ≃ᵐ Space q × ℝ where
  toEquiv :=
    { toFun := movingScale A B
      invFun := fun p => (fun i => A * p.1 i, B * p.2)
      left_inv := by
        intro p
        ext i
        · simp only [movingScale, div_eq_mul_inv]
          field_simp [hA, hB]
        · simp only [movingScale, div_eq_mul_inv]
          field_simp [hA, hB]
      right_inv := by
        intro p
        ext i
        · simp only [movingScale, div_eq_mul_inv]
          field_simp [hA, hB]
        · simp only [movingScale, div_eq_mul_inv]
          field_simp [hA, hB] }
  measurable_toFun := by change Measurable (movingScale A B); unfold movingScale; fun_prop
  measurable_invFun := by change Measurable (fun p : Space q × ℝ => (fun i => A * p.1 i, B * p.2)); fun_prop

def shearEquiv (j : Fin (q+1)) (A B : ℝ) (g : Space q → ℝ)
    (hg : Measurable g) (hA : A ≠ 0) (hB : B ≠ 0) :
    Space (q+1) ≃ᵐ Space q × ℝ :=
  (coordinateSplit j).trans ((movingShiftEquiv g hg).trans (movingScaleEquiv A B hA hB))

theorem shear_eq_shearEquiv (j : Fin (q+1)) (A B : ℝ) (g : Space q → ℝ)
    (hg : Measurable g) (hA : A ≠ 0) (hB : B ≠ 0) :
    shear j A B g = shearEquiv j A B g hg hA hB := rfl

theorem entropyIntegrand_mul {d : ℕ} {c : ℝ} (hc : 0 < c)
    {f : Space d → ℝ} {x : Space d} (hx : 0 ≤ f x) :
    entropyIntegrand (fun y => c * f y) x =
      c * entropyIntegrand f x + c * f x * Real.log c := by
  unfold entropyIntegrand
  by_cases hzero : f x = 0
  · simp [hzero]
  · have hxpos : 0 < f x := lt_of_le_of_ne hx (Ne.symm hzero)
    rw [Real.log_mul hc.ne' hxpos.ne']
    ring

def productEntropyIntegrand (ρ : Space q × ℝ → ℝ) (y : Space q × ℝ) :=
  ρ y * Real.log (ρ y)

theorem productEntropyIntegrand_mul {c : ℝ} (hc : 0 < c)
    {ρ : Space q × ℝ → ℝ} {y : Space q × ℝ} (hy : 0 ≤ ρ y) :
    productEntropyIntegrand (fun z => c * ρ z) y =
      c * productEntropyIntegrand ρ y + c * ρ y * Real.log c := by
  unfold productEntropyIntegrand
  by_cases hzero : ρ y = 0
  · simp [hzero]
  · have hypos : 0 < ρ y := lt_of_le_of_ne hy (Ne.symm hzero)
    rw [Real.log_mul hc.ne' hypos.ne']
    ring

theorem shear_entropy_identity_of_densities
    {f : Space (q+1) → ℝ} {ρ : Space q × ℝ → ℝ}
    {μ : Measure (Space (q+1))} [IsProbabilityMeasure μ]
    {j : Fin (q+1)} {A B : ℝ} {g : Space q → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hg : Measurable g)
    (hf : Density f) (hμ : μ = densityMeasure f)
    (hρmeas : Measurable ρ) (hρnonneg : ∀ y, 0 ≤ ρ y)
    (hiρ : Integrable (productEntropyIntegrand ρ))
    (hν : μ.map (shear j A B g) =
      (volume : Measure (Space q × ℝ)).withDensity (fun y => ENNReal.ofReal (ρ y)))
    (hchange : ρ ∘ shear j A B g =ᵐ[volume]
      (fun x => ((A ^ q) * B) * f x)) :
    H μ + jointEntropy (μ.map (shear j A B g)) = -Real.log ((A ^ q) * B) := by
  have hmass : ∫ x, f x = 1 := by
    rw [← hf.mass_eq, ← hμ]
    simp [mass]
  let c : ℝ := (A ^ q) * B
  have hc : 0 < c := by dsimp [c]; positivity
  have hvol := shear_measurePreserving_volume (j := j) hA hB hg
  have hTmeas : Measurable (shear j A B g) := by
    rw [shear_eq_shearEquiv j A B g hg hA.ne' hB.ne']
    exact (shearEquiv j A B g hg hA.ne' hB.ne').measurable
  have hφ : Integrable (productEntropyIntegrand ρ) volume := hiρ
  have hφmap : Integrable (productEntropyIntegrand ρ)
      (Measure.map (shear j A B g) (volume : Measure (Space (q+1)))) := by
    rw [hvol]
    exact hφ.smul_measure (by simp)
  have hmapint := MeasureTheory.integral_map hTmeas.aemeasurable hφmap.aestronglyMeasurable
  have hcomp : Integrable (fun x => productEntropyIntegrand ρ (shear j A B g x)) :=
    (integrable_map_measure hφmap.aestronglyMeasurable hTmeas.aemeasurable).mp hφmap
  have hcompEq : (fun x => productEntropyIntegrand ρ (shear j A B g x)) =ᵐ[volume]
      (fun x => entropyIntegrand (fun y => c * f y) x) := by
    filter_upwards [hchange] with x hx
    change ρ (shear j A B g x) = c * f x at hx
    simp [productEntropyIntegrand, entropyIntegrand, hx]
  have hscaledIntegrable : Integrable (entropyIntegrand (fun y => c * f y)) :=
    hcomp.congr hcompEq
  have hsumScaled : Integrable (fun x =>
      c * entropyIntegrand f x + c * f x * Real.log c) := by
    refine hscaledIntegrable.congr ?_
    filter_upwards [ae_of_all volume (fun x => hf.nonneg x)] with x hx
    exact entropyIntegrand_mul hc hx
  have hifc : Integrable (fun x => c * entropyIntegrand f x) := by
    have htail : Integrable (fun x => c * f x * Real.log c) := by
      have htail := hf.integrable.const_mul (c * Real.log c)
      convert htail using 1
      funext x
      ring
    have hsub := hsumScaled.sub htail
    have heq : (fun x =>
        c * entropyIntegrand f x + c * f x * Real.log c - c * f x * Real.log c) =
        (fun x => c * entropyIntegrand f x) := by
      funext x
      ring
    exact heq ▸ hsub
  have hif : Integrable (entropyIntegrand f) := by
    have hcInv : c⁻¹ * c = 1 := inv_mul_cancel₀ hc.ne'
    have hcscaled := hifc.const_mul c⁻¹
    have heq : (fun x => c⁻¹ * (c * entropyIntegrand f x)) = entropyIntegrand f := by
      funext x
      rw [← mul_assoc, hcInv, one_mul]
    exact heq ▸ hcscaled
  have hscaleint : (∫ y, productEntropyIntegrand ρ y ∂
      Measure.map (shear j A B g) (volume : Measure (Space (q+1)))) =
      c * (∫ y, productEntropyIntegrand ρ y) := by
    rw [hvol, integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul]
    rfl
  have hpull : (∫ x, productEntropyIntegrand ρ (shear j A B g x)) =
      ∫ x, entropyIntegrand (fun y => c * f y) x := by
    apply integral_congr_ae
    filter_upwards [hchange] with x hx
    change ρ (shear j A B g x) = c * f x at hx
    rw [show productEntropyIntegrand ρ (shear j A B g x) =
      (ρ (shear j A B g x)) * Real.log (ρ (shear j A B g x)) from rfl, hx]
    rfl
  have hmapformula : c * (∫ y, productEntropyIntegrand ρ y) =
      c * (∫ x, entropyIntegrand f x) + c * Real.log c := by
    calc
      c * (∫ y, productEntropyIntegrand ρ y) = ∫ x, productEntropyIntegrand ρ (shear j A B g x) := by
        rw [← hscaleint, ← hmapint]
      _ = ∫ x, entropyIntegrand (fun y => c * f y) x := hpull
      _ = ∫ x, (c * entropyIntegrand f x + c * f x * Real.log c) := by
        apply integral_congr_ae
        filter_upwards [ae_of_all volume (fun x => hf.nonneg x)] with x hx
        exact entropyIntegrand_mul hc hx
      _ = c * (∫ x, entropyIntegrand f x) + c * Real.log c := by
        calc
          (∫ x, c * entropyIntegrand f x + c * f x * Real.log c) =
              (∫ x, c * entropyIntegrand f x) + (∫ x, (c * Real.log c) * f x) := by
            have hfun : (fun x => c * entropyIntegrand f x + c * f x * Real.log c) =
                (fun x => c * entropyIntegrand f x + (c * Real.log c) * f x) := by
              funext x
              ring
            rw [hfun, integral_add (hif.const_mul c) (hf.integrable.const_mul (c * Real.log c))]
          _ = c * (∫ x, entropyIntegrand f x) + (c * Real.log c) * (∫ x, f x) := by
            rw [integral_const_mul, integral_const_mul]
          _ = c * (∫ x, entropyIntegrand f x) + c * Real.log c := by rw [hmass]; ring
  have hj : jointEntropy (μ.map (shear j A B g)) = -∫ y, productEntropyIntegrand ρ y := by
    unfold jointEntropy productEntropyIntegrand
    congr 1
    apply integral_congr_ae
    have hρrn : (μ.map (shear j A B g)).rnDeriv volume =ᵐ[volume]
        (fun y => ENNReal.ofReal (ρ y)) := by
      rw [hν]
      exact Measure.rnDeriv_withDensity volume (ENNReal.measurable_ofReal.comp hρmeas)
    filter_upwards [hρrn] with y hy
    rw [hy, ENNReal.toReal_ofReal (hρnonneg y)]
  have hH : H μ = ∫ x, entropyIntegrand f x := H_eq hf hμ
  rw [hH, hj]
  have hcne : c ≠ 0 := ne_of_gt hc
  have hdiv := congrArg (fun z : ℝ => z / c) hmapformula
  have hsum : (∫ y, productEntropyIntegrand ρ y) =
      (∫ x, entropyIntegrand f x) + Real.log c := by
    field_simp [hcne] at hdiv
    nlinarith [hdiv]
  rw [hsum]
  ring

theorem shear_pullback_density
    {ρ : Space q × ℝ → ℝ} {μ : Measure (Space (q+1))}
    [IsProbabilityMeasure μ] {j : Fin (q+1)} {A B : ℝ} {g : Space q → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hg : Measurable g)
    (hρmeas : Measurable ρ) (hρnonneg : ∀ y, 0 ≤ ρ y)
    (hν : μ.map (shear j A B g) =
      (volume : Measure (Space q × ℝ)).withDensity (fun y => ENNReal.ofReal (ρ y))) :
    ρ ∘ shear j A B g =ᵐ[volume]
      (fun x => ((A ^ q) * B) * canonicalDensity μ x) := by
  let c : ℝ := (A ^ q) * B
  have hc : 0 < c := by dsimp [c]; positivity
  have hvol := shear_measurePreserving_volume (j := j) hA hB hg
  have heq : (shear j A B g) = shearEquiv j A B g hg hA.ne' hB.ne' :=
    shear_eq_shearEquiv j A B g hg hA.ne' hB.ne'
  have hTmeas : Measurable (shear j A B g) := by
    rw [heq]
    exact (shearEquiv j A B g hg hA.ne' hB.ne').measurable
  have hνrn : (μ.map (shear j A B g)).rnDeriv volume =ᵐ[volume]
      (fun y => ENNReal.ofReal (ρ y)) := by
    rw [hν]
    exact Measure.rnDeriv_withDensity volume (ENNReal.measurable_ofReal.comp hρmeas)
  have hmapac : Measure.map (shear j A B g) (volume : Measure (Space (q+1))) ≪ volume := by
    rw [hvol]
    exact Measure.smul_absolutelyContinuous
  have hνscale : (μ.map (shear j A B g)).rnDeriv
      (ENNReal.ofReal c • ((volume : Measure (Space q)).prod (volume : Measure ℝ))) =ᵐ[volume]
      (ENNReal.ofReal c)⁻¹ • (μ.map (shear j A B g)).rnDeriv volume := by
    exact Measure.rnDeriv_smul_right_of_ne_top (μ.map (shear j A B g))
      ((volume : Measure (Space q)).prod (volume : Measure ℝ))
      (ne_of_gt (ENNReal.ofReal_pos.mpr hc)) (by simp)
  have hνscalePull := ae_eq_comp hTmeas.aemeasurable
    (hνscale.filter_mono hmapac.ae_le)
  have hνrnPull := ae_eq_comp hTmeas.aemeasurable
    (hνrn.filter_mono hmapac.ae_le)
  have hmaprn := (shearEquiv j A B g hg hA.ne' hB.ne').measurableEmbedding.rnDeriv_map μ volume
  have hmaprn' : (fun x => (μ.map (shear j A B g)).rnDeriv
      (ENNReal.ofReal c • ((volume : Measure (Space q)).prod (volume : Measure ℝ)))
      (shear j A B g x) ) =ᵐ[volume]
      μ.rnDeriv volume := by
    rw [← heq, hvol] at hmaprn
    simpa only [c] using hmaprn
  have hcombined : (fun x =>
      (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal (ρ (shear j A B g x))) =ᵐ[volume]
      (fun x => μ.rnDeriv volume x) := by
    filter_upwards [hνscalePull, hνrnPull, hmaprn'] with x hscale hrn hmap
    have hscale' := hscale
    have hrn' := hrn
    change (μ.map (shear j A B g)).rnDeriv
        (ENNReal.ofReal c • ((volume : Measure (Space q)).prod (volume : Measure ℝ)))
        (shear j A B g x) =
      ((ENNReal.ofReal c)⁻¹ • (μ.map (shear j A B g)).rnDeriv volume) (shear j A B g x) at hscale'
    change (μ.map (shear j A B g)).rnDeriv volume (shear j A B g x) =
      ENNReal.ofReal (ρ (shear j A B g x)) at hrn'
    simp only [Pi.smul_apply] at hscale'
    rw [hrn'] at hscale'
    have hscale'' : (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal (ρ (shear j A B g x)) =
        (μ.map (shear j A B g)).rnDeriv
          (ENNReal.ofReal c • ((volume : Measure (Space q)).prod (volume : Measure ℝ)))
          (shear j A B g x) := by
      simpa [ENNReal.smul_def] using hscale'.symm
    exact hscale''.trans hmap
  filter_upwards [hcombined, μ.rnDeriv_lt_top volume] with x hx htop
  have hreal := congrArg ENNReal.toReal hx
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hc.le, ENNReal.toReal_ofReal (hρnonneg _)] at hreal
  rw [← show canonicalDensity μ x = (μ.rnDeriv volume x).toReal from rfl] at hreal
  field_simp [hc.ne'] at hreal
  simpa [c] using hreal

theorem shear_source_ac
    {ρ : Space q × ℝ → ℝ} {μ : Measure (Space (q+1))}
    [IsProbabilityMeasure μ] {j : Fin (q+1)} {A B : ℝ} {g : Space q → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hg : Measurable g)
    (hν : μ.map (shear j A B g) =
      (volume : Measure (Space q × ℝ)).withDensity (fun y => ENNReal.ofReal (ρ y))) :
    μ ≪ (volume : Measure (Space (q+1))) := by
  let e := shearEquiv j A B g hg hA.ne' hB.ne'
  have heq : shear j A B g = e := shear_eq_shearEquiv j A B g hg hA.ne' hB.ne'
  have hvol := shear_measurePreserving_volume (j := j) hA hB hg
  let c : ℝ := (A ^ q) * B
  have hc : 0 < c := by dsimp [c]; positivity
  have hνac : μ.map (shear j A B g) ≪ (volume : Measure (Space q × ℝ)) := by
    rw [hν]
    exact withDensity_absolutelyContinuous _ _
  have hμeq : μ = (μ.map (shear j A B g)).map e.symm := by
    rw [heq]
    exact (MeasurableEquiv.map_symm_map e).symm
  have hvolInv : (volume : Measure (Space q × ℝ)).map e.symm =
      (ENNReal.ofReal c)⁻¹ • (volume : Measure (Space (q+1))) := by
    have hmap := congrArg (fun ν => Measure.map e.symm ν) hvol
    rw [heq, Measure.map_smul _ e.symm.measurable.aemeasurable,
      MeasurableEquiv.map_symm_map] at hmap
    rw [← Measure.volume_eq_prod] at hmap
    calc
      (volume : Measure (Space q × ℝ)).map e.symm =
          (ENNReal.ofReal c)⁻¹ •
            ((ENNReal.ofReal c) • (volume : Measure (Space q × ℝ)).map e.symm) := by
        simp [smul_smul, ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hc))]
      _ = (ENNReal.ofReal c)⁻¹ • (volume : Measure (Space (q+1))) := by rw [← hmap]
  have hμac' : (μ.map (shear j A B g)).map e.symm ≪
      (volume : Measure (Space q × ℝ)).map e.symm :=
    e.symm.measurableEmbedding.absolutelyContinuous_map hνac
  rw [hvolInv] at hμac'
  have hfixed : (μ.map (shear j A B g)).map e.symm ≪
      (volume : Measure (Space (q+1))) := hμac'.trans Measure.smul_absolutelyContinuous
  exact hμeq.symm ▸ hfixed

theorem shear_entropy_identity
    {ρ : Space q × ℝ → ℝ} {μ : Measure (Space (q+1))}
    [IsProbabilityMeasure μ] {j : Fin (q+1)} {A B : ℝ} {g : Space q → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hg : Measurable g)
    (hρmeas : Measurable ρ) (hρnonneg : ∀ y, 0 ≤ ρ y)
    (hν : μ.map (shear j A B g) =
      (volume : Measure (Space q × ℝ)).withDensity (fun y => ENNReal.ofReal (ρ y)))
    (hiρ : Integrable (productEntropyIntegrand ρ)) :
    H μ + jointEntropy (μ.map (shear j A B g)) = -Real.log ((A ^ q) * B) := by
  have hac := shear_source_ac hA hB hg hν
  have hs := canonical_density hac
  have hchange := shear_pullback_density hA hB hg hρmeas hρnonneg hν
  exact shear_entropy_identity_of_densities hA hB hg hs.1 hs.2 hρmeas hρnonneg hiρ hν hchange

end Moving
end
end Landau.Sharp
