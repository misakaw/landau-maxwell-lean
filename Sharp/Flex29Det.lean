module
public import Sharp.Flex29Data
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Matrix Filter Topology
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Flex
variable {d : ℕ}

/-- An entrywise derivative for a covariance path in arbitrary finite dimension. -/
def HasMatDerivAt (P : ℝ → (Mat d)) (B : Mat d) (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun s => P s i j) (B i j) t

def detSpeed (A B : Mat d) : ℝ :=
  ∑ j, (A.updateCol j (fun i => B i j)).det

theorem det_hasDerivAt (P : ℝ → Mat d) (B : Mat d) (t : ℝ)
    (hP : HasMatDerivAt P B t) :
    HasDerivAt (fun s => (P s).det) (detSpeed (P t) B) t := by
  have hv (σ : Equiv.Perm (Fin d)) := (HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i s => P s (σ i) i) (f' := fun i => B (σ i) i)
    (fun i _ => hP (σ i) i)).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
  have hv' := HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ => hv σ)
  simp_rw [Matrix.det_apply']
  apply hv'.congr_deriv
  simp only [smul_eq_mul,Finset.mul_sum,detSpeed,Matrix.det_apply']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun σ _ => ?_))
  congr 1
  rw [← Finset.prod_erase_mul _ (fun j => (P t).updateCol i
    (fun a => B a i) (σ j) j) (Finset.mem_univ i)]
  congr 1
  · refine Finset.prod_congr rfl (fun j hj => ?_)
    simp [(Finset.mem_erase.mp hj).1]
  simp

theorem detSpeed_eq_trace_adjugate (A B : Mat d) :
    detSpeed A B = Matrix.trace (A.adjugate * B) := by
  unfold detSpeed
  simp_rw [← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec]
  rfl

theorem detSpeed_eq_det_trace_inv (A B : Mat d) (hdet : A.det ≠ 0) :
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
def adjSpeed (A B : Mat d) : Mat d := fun i j =>
  detSpeed (A.updateRow j (Pi.single i 1)) (B.updateRow j 0)

theorem adjugate_hasDerivAt (P : ℝ → (Mat d)) (B : Mat d) (t : ℝ)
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

theorem matrixPath_hasDerivAt (P : ℝ → (Mat d)) (B : Mat d) (t : ℝ)
    (hP : HasMatDerivAt P B t) : HasDerivAt P B t := by
  exact hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr (hP i))

def inverseSpeed (A B : Mat d) : Mat d :=
  (-detSpeed A B / A.det ^ 2) • A.adjugate + A.det⁻¹ • adjSpeed A B

theorem inverse_hasDerivAt_raw (P : ℝ → (Mat d)) (B : Mat d) (t : ℝ)
    (hP : HasMatDerivAt P B t) (hpos : (P t).PosDef) :
    HasDerivAt (fun s => (P s)⁻¹) (inverseSpeed (P t) B) t := by
  let A : Mat d := P t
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

theorem mulEntry_hasDerivAt (P Q : ℝ → (Mat d)) (B C : Mat d) (t : ℝ)
    (hP : HasMatDerivAt P B t) (hQ : HasMatDerivAt Q C t) (i j : Fin d) :
    HasDerivAt (fun s => (P s * Q s) i j) ((B * Q t + P t * C) i j) t := by
  simp only [Matrix.mul_apply,Matrix.add_apply,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (A := fun k s => P s i k * Q s k j)
    (A' := fun k => B i k * Q t k j + P t i k * C k j)
    (fun k _ => (hP i k).mul (hQ k j))

theorem inv_hasDerivAt (P : ℝ → (Mat d)) (B : Mat d) (t : ℝ)
    (hP : HasMatDerivAt P B t) (hpos : (P t).PosDef) :
    HasMatDerivAt (fun s => (P s)⁻¹)
      (-((P t)⁻¹ * B * (P t)⁻¹)) t := by
  let A : Mat d := P t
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
  have hprodEq : (fun s => P s * (P s)⁻¹) =ᶠ[nhds t] (fun _ => (1 : Mat d)) := by
    filter_upwards [hdetNeEvent] with s hs
    exact (P s).mul_nonsing_inv (isUnit_iff_ne_zero.mpr hs)
  have hEq : B * A⁻¹ + A * inverseSpeed A B = 0 := by
    ext i j
    have hentry := hprod i j
    have hevent : (fun s => (P s * (P s)⁻¹) i j) =ᶠ[nhds t]
        (fun _ => (1 : Mat d) i j) := by
      filter_upwards [hprodEq] with s hs
      exact congrFun (congrFun hs i) j
    have hconst := hentry.congr_of_eventuallyEq hevent.symm
    have hzero : HasDerivAt (fun _ : ℝ => (1 : Mat d) i j) 0 t :=
      hasDerivAt_const t ((1 : Mat d) i j)
    have hval := hconst.unique hzero
    simpa using hval
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdetne
  have hleft := congrArg (fun X : Mat d => A⁻¹ * X) hEq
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

#print axioms det_hasDerivAt
#print axioms inv_hasDerivAt

end Flex
end
end Landau.Sharp
