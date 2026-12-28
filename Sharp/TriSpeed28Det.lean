module
public import Sharp.TriGauss28Data
public import Mathlib.Analysis.Calculus.Deriv.Prod
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false

namespace TriGauss

/-- Entrywise derivative data for a path of 3 by 3 real matrices. -/
def HasMatDerivAt (P : ℝ → Mat) (B : Mat) (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun s => P s i j) (B i j) t

theorem mul3_hasDerivAt (f g h : ℝ → ℝ) (df dg dh t : ℝ)
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) (hh : HasDerivAt h dh t) :
    HasDerivAt (fun s => f s * g s * h s)
      (df * g t * h t + f t * dg * h t + f t * g t * dh) t := by
  have hraw := (hf.mul hg).mul hh
  apply hraw.congr_deriv
  simp only [Pi.mul_apply]
  ring

/-- The directional derivative of the three dimensional determinant. -/
def detSpeed (A B : Mat) : ℝ :=
  B 0 0 * A 1 1 * A 2 2 + A 0 0 * B 1 1 * A 2 2 + A 0 0 * A 1 1 * B 2 2
  - B 0 0 * A 1 2 * A 2 1 - A 0 0 * B 1 2 * A 2 1 - A 0 0 * A 1 2 * B 2 1
  - B 0 1 * A 1 0 * A 2 2 - A 0 1 * B 1 0 * A 2 2 - A 0 1 * A 1 0 * B 2 2
  + B 0 1 * A 1 2 * A 2 0 + A 0 1 * B 1 2 * A 2 0 + A 0 1 * A 1 2 * B 2 0
  + B 0 2 * A 1 0 * A 2 1 + A 0 2 * B 1 0 * A 2 1 + A 0 2 * A 1 0 * B 2 1
  - B 0 2 * A 1 1 * A 2 0 - A 0 2 * B 1 1 * A 2 0 - A 0 2 * A 1 1 * B 2 0

theorem det_hasDerivAt (P : ℝ → Mat) (B : Mat) (t : ℝ)
    (hP : HasMatDerivAt P B t) :
    HasDerivAt (fun s => (P s).det) (detSpeed (P t) B) t := by
  have h0 := mul3_hasDerivAt (fun s => P s 0 0) (fun s => P s 1 1) (fun s => P s 2 2)
    (B 0 0) (B 1 1) (B 2 2) t (hP 0 0) (hP 1 1) (hP 2 2)
  have h1 := mul3_hasDerivAt (fun s => P s 0 0) (fun s => P s 1 2) (fun s => P s 2 1)
    (B 0 0) (B 1 2) (B 2 1) t (hP 0 0) (hP 1 2) (hP 2 1)
  have h2 := mul3_hasDerivAt (fun s => P s 0 1) (fun s => P s 1 0) (fun s => P s 2 2)
    (B 0 1) (B 1 0) (B 2 2) t (hP 0 1) (hP 1 0) (hP 2 2)
  have h3 := mul3_hasDerivAt (fun s => P s 0 1) (fun s => P s 1 2) (fun s => P s 2 0)
    (B 0 1) (B 1 2) (B 2 0) t (hP 0 1) (hP 1 2) (hP 2 0)
  have h4 := mul3_hasDerivAt (fun s => P s 0 2) (fun s => P s 1 0) (fun s => P s 2 1)
    (B 0 2) (B 1 0) (B 2 1) t (hP 0 2) (hP 1 0) (hP 2 1)
  have h5 := mul3_hasDerivAt (fun s => P s 0 2) (fun s => P s 1 1) (fun s => P s 2 0)
    (B 0 2) (B 1 1) (B 2 0) t (hP 0 2) (hP 1 1) (hP 2 0)
  let expanded : ℝ → ℝ := fun s =>
    P s 0 0 * P s 1 1 * P s 2 2 - P s 0 0 * P s 1 2 * P s 2 1
      - P s 0 1 * P s 1 0 * P s 2 2 + P s 0 1 * P s 1 2 * P s 2 0
      + P s 0 2 * P s 1 0 * P s 2 1 - P s 0 2 * P s 1 1 * P s 2 0
  have hchain := (((((h0.sub h1).sub h2).add h3).add h4).sub h5)
  have hraw : HasDerivAt expanded (detSpeed (P t) B) t := by
    have htmp : HasDerivAt expanded
        (detSpeed (P t) B) t := hchain.congr_deriv (by dsimp [detSpeed]; ring)
    exact htmp
  have hfun : (fun s => (P s).det) = expanded := by
    funext s
    rw [Matrix.det_fin_three]
  have hraw' := hraw.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => congrFun hfun s)
  exact hraw'

theorem detSpeed_eq_trace_adjugate (A B : Mat) :
    detSpeed A B = Matrix.trace (A.adjugate * B) := by
  simp [detSpeed, Matrix.trace, Matrix.mul_apply, Matrix.adjugate_apply,
    Matrix.det_fin_three, Fin.sum_univ_succ]
  ring

theorem detSpeed_eq_det_trace_inv (A B : Mat) (hdet : A.det ≠ 0) :
    detSpeed A B = A.det * Matrix.trace (A⁻¹ * B) := by
  rw [detSpeed_eq_trace_adjugate]
  have htrace : Matrix.trace (A⁻¹ * B) = A.det⁻¹ * Matrix.trace (A.adjugate * B) := by
    calc
      Matrix.trace (A⁻¹ * B) = Matrix.trace ((Ring.inverse A.det • A.adjugate) * B) := by
        rw [Matrix.inv_def]
      _ = Matrix.trace (Ring.inverse A.det • (A.adjugate * B)) := by rw [Matrix.smul_mul]
      _ = Ring.inverse A.det * Matrix.trace (A.adjugate * B) := by
        rw [Matrix.trace_smul, smul_eq_mul]
      _ = A.det⁻¹ * Matrix.trace (A.adjugate * B) := by rw [Ring.inverse_eq_inv]
  rw [htrace]
  field_simp [hdet]

/-- The directional derivative of the adjugate, written entrywise as a cofactor
determinant derivative. -/
def adjSpeed (A B : Mat) : Mat := fun i j =>
  detSpeed (A.updateRow j (Pi.single i 1)) (B.updateRow j 0)

theorem adjugate_hasDerivAt (P : ℝ → Mat) (B : Mat) (t : ℝ)
    (hP : HasMatDerivAt P B t) :
    HasDerivAt (fun s => (P s).adjugate) (adjSpeed (P t) B) t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hQ : HasMatDerivAt
      (fun s => (P s).updateRow j (Pi.single i 1)) (B.updateRow j 0) t := by
    intro k l
    by_cases hk : k = j
    · subst k
      simpa [Matrix.updateRow_apply] using
        (hasDerivAt_const t ((Pi.single i 1) l))
    · have hfun : (fun s => (P s).updateRow j (Pi.single i 1) k l) =
          (fun s => P s k l) := by
        funext s
        simp [Matrix.updateRow_apply, hk]
      have hh := (hP k l).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => congrFun hfun s)
      simpa [Matrix.updateRow_apply, hk] using hh
  have hdet := det_hasDerivAt
    (fun s => (P s).updateRow j (Pi.single i 1)) (B.updateRow j 0) t hQ
  have hfun : (fun s => (P s).adjugate i j) =
      (fun s => ((P s).updateRow j (Pi.single i 1)).det) := by
    funext s
    exact Matrix.adjugate_apply (P s) i j
  exact hdet.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => congrFun hfun s)

theorem matrixPath_hasDerivAt (P : ℝ → Mat) (B : Mat) (t : ℝ)
    (hP : HasMatDerivAt P B t) : HasDerivAt P B t := by
  exact hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr (hP i))

def inverseSpeed (A B : Mat) : Mat :=
  (-detSpeed A B / A.det ^ 2) • A.adjugate + A.det⁻¹ • adjSpeed A B

theorem inverse_hasDerivAt_raw (P : ℝ → Mat) (B : Mat) (t : ℝ)
    (hP : HasMatDerivAt P B t) (hpos : (P t).PosDef) :
    HasDerivAt (fun s => (P s)⁻¹) (inverseSpeed (P t) B) t := by
  let A : Mat := P t
  have hdet : HasDerivAt (fun s => (P s).det) (detSpeed A B) t := by
    simpa [A] using det_hasDerivAt P B t hP
  have hdetne : A.det ≠ 0 := ne_of_gt hpos.det_pos
  have hdetInv := hdet.inv hdetne
  have hAdj : HasDerivAt (fun s => (P s).adjugate) (adjSpeed A B) t := by
    simpa [A] using adjugate_hasDerivAt P B t hP
  have hraw : HasDerivAt (fun s => (P s)⁻¹) (inverseSpeed A B) t := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    have hAdjEntry : HasDerivAt (fun s => (P s).adjugate i j)
        (adjSpeed A B i j) t := by
      have hRow := (hasDerivAt_pi.mp hAdj) i
      exact (hasDerivAt_pi.mp hRow) j
    have hprod := hdetInv.mul hAdjEntry
    have hfunEntry : (fun s => ((P s)⁻¹) i j) =
        (fun s => (P s).det⁻¹ * (P s).adjugate i j) := by
      funext s
      simp [Matrix.inv_def, Ring.inverse_eq_inv]
    have hval :
        (-(detSpeed A B) / A.det ^ 2) * A.adjugate i j + A.det⁻¹ * adjSpeed A B i j =
          inverseSpeed A B i j := by
      simp [inverseSpeed]
    exact (hprod.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => congrFun hfunEntry s)).congr_deriv hval
  simpa [A] using hraw

theorem mulEntry_hasDerivAt (P Q : ℝ → Mat) (B C : Mat) (t : ℝ)
    (hP : HasMatDerivAt P B t) (hQ : HasMatDerivAt Q C t) (i j : Fin 3) :
    HasDerivAt (fun s => (P s * Q s) i j) ((B * Q t + P t * C) i j) t := by
  have h0 := (hP i 0).mul (hQ 0 j)
  have h1 := (hP i 1).mul (hQ 1 j)
  have h2 := (hP i 2).mul (hQ 2 j)
  have hraw := (h0.add h1).add h2
  have hfun : (fun s => (P s * Q s) i j) =
      (fun s => P s i 0 * Q s 0 j + P s i 1 * Q s 1 j + P s i 2 * Q s 2 j) := by
    funext s
    simp [Matrix.mul_apply, Fin.sum_univ_succ]
    ring
  have hderiv :
      (B i 0 * Q t 0 j + P t i 0 * C 0 j +
        (B i 1 * Q t 1 j + P t i 1 * C 1 j) +
        (B i 2 * Q t 2 j + P t i 2 * C 2 j)) =
      ((B * Q t + P t * C) i j) := by
    simp [Matrix.mul_apply, Fin.sum_univ_succ]
    ring
  exact (hraw.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => congrFun hfun s)).congr_deriv hderiv

theorem inv_hasDerivAt (P : ℝ → Mat) (B : Mat) (t : ℝ)
    (hP : HasMatDerivAt P B t) (hpos : (P t).PosDef) :
    HasMatDerivAt (fun s => (P s)⁻¹)
      (-((P t)⁻¹ * B * (P t)⁻¹)) t := by
  let A : Mat := P t
  have hdetne : A.det ≠ 0 := by
    dsimp [A]
    exact hpos.det_pos.ne'
  have hraw := inverse_hasDerivAt_raw P B t hP hpos
  have hrawEntries : HasMatDerivAt (fun s => (P s)⁻¹) (inverseSpeed A B) t := by
    intro i j
    have hrow := (hasDerivAt_pi.mp hraw) i
    exact (hasDerivAt_pi.mp hrow) j
  have hprod : HasMatDerivAt (fun s => P s * (P s)⁻¹)
      (B * A⁻¹ + A * inverseSpeed A B) t := by
    intro i j
    simpa [A] using
      mulEntry_hasDerivAt P (fun s => (P s)⁻¹) B (inverseSpeed A B) t
        hP hrawEntries i j
  have hdet := det_hasDerivAt P B t hP
  have hdetNeEvent : ∀ᶠ s in nhds t, (P s).det ≠ 0 :=
    hdet.continuousAt.eventually_ne hdetne
  have hprodEq : (fun s => P s * (P s)⁻¹) =ᶠ[nhds t] (fun _ => (1 : Mat)) := by
    filter_upwards [hdetNeEvent] with s hs
    exact (P s).mul_nonsing_inv (isUnit_iff_ne_zero.mpr hs)
  have hEq : B * A⁻¹ + A * inverseSpeed A B = 0 := by
    ext i j
    have hentry := hprod i j
    have hevent : (fun s => (P s * (P s)⁻¹) i j) =ᶠ[nhds t]
        (fun _ => (1 : Mat) i j) := by
      filter_upwards [hprodEq] with s hs
      exact congrFun (congrFun hs i) j
    have hconst := hentry.congr_of_eventuallyEq hevent.symm
    have hzero : HasDerivAt (fun _ : ℝ => (1 : Mat) i j) 0 t :=
      hasDerivAt_const t ((1 : Mat) i j)
    have hval := hconst.unique hzero
    simpa using hval
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdetne
  have hleft := congrArg (fun X : Mat => A⁻¹ * X) hEq
  have hcancel : A⁻¹ * (A * inverseSpeed A B) = inverseSpeed A B := by
    calc
      A⁻¹ * (A * inverseSpeed A B) = (A⁻¹ * A) * inverseSpeed A B := by
        rw [← Matrix.mul_assoc]
      _ = 1 * inverseSpeed A B := by rw [A.nonsing_inv_mul hunit]
      _ = inverseSpeed A B := by simp
  have hsum : A⁻¹ * B * A⁻¹ + inverseSpeed A B = 0 := by
    have hleft' : A⁻¹ * (B * A⁻¹) + A⁻¹ * (A * inverseSpeed A B) = 0 := by
      simpa [Matrix.mul_add, Matrix.zero_mul] using hleft
    calc
      A⁻¹ * B * A⁻¹ + inverseSpeed A B =
          A⁻¹ * (B * A⁻¹) + inverseSpeed A B := by rw [Matrix.mul_assoc]
      _ = A⁻¹ * (B * A⁻¹) + A⁻¹ * (A * inverseSpeed A B) :=
          congrArg (fun z => A⁻¹ * (B * A⁻¹) + z) hcancel.symm
      _ = 0 := hleft'
  have hsum' : inverseSpeed A B + A⁻¹ * B * A⁻¹ = 0 := by
    simpa [add_comm] using hsum
  have hspeed : inverseSpeed A B = - (A⁻¹ * B * A⁻¹) :=
    eq_neg_of_add_eq_zero_left hsum'
  intro i j
  have hrow := (hasDerivAt_pi.mp hraw) i
  have hentry := (hasDerivAt_pi.mp hrow) j
  have hderiv : inverseSpeed A B i j = - (A⁻¹ * B * A⁻¹) i j := by
    exact congrFun (congrFun hspeed i) j
  simpa [A] using hentry.congr_deriv hderiv

end TriGauss
end
end Landau.Sharp
