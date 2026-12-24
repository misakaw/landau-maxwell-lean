module

public import Landau.TensorCost
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Euclidean similarities in the velocity variables

The norm on the function space Fin d → ℝ is the supremum norm.
The structure explicitly preserves the Euclidean dot product up to
one positive factor. Both the inverse and the Jacobian are computed.
-/

namespace Landau.Velocity
open MeasureTheory Set
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ}

theorem vdot_self (x : Space d) : vdot x x = r2 x := by simp [vdot,r2,sq]

theorem vdot_basis (x : Space d) (i : Fin d) : vdot x (e i) = x i := by
  simp [vdot,e]

theorem vdot_basis_left (x : Space d) (i : Fin d) : vdot (e i) x = x i := by
  simp [vdot,e]

theorem vdot_smul (x y : Space d) (a b : ℝ) :
    vdot (a • x) (b • y) = a*b*vdot x y := by
  simp only [vdot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem r2_smul (x : Space d) (a : ℝ) : r2 (a • x) = a^2 * r2 x := by
  rw [← vdot_self,vdot_smul,vdot_self,sq]

theorem expand_e (x : Space d) : (∑ i, x i • e i) = x := by
  ext j
  simp [Finset.sum_apply,e]

theorem expand_linear {F : Type*} [AddCommMonoid F] [Module ℝ F] (T : Space d →ₗ[ℝ] F)
    (x : Space d) : (∑ i, x i • T (e i)) = T x := by
  simp_rw [← map_smul,← map_sum,expand_e]

structure Similarity (d : ℕ) where
  L : Space d ≃L[ℝ] Space d
  offset : Space d
  factor : ℝ
  pos : 0 < factor
  dot : ∀ x y, vdot (L x) (L y) = factor * vdot x y

namespace Similarity
variable (P : Similarity d)

def act (x : Space d) := P.L x + P.offset

def homeo : Space d ≃ₜ Space d := P.L.toHomeomorph.trans (Homeomorph.addRight P.offset)

def symm : Similarity d where
  L := P.L.symm
  offset := -P.L.symm P.offset
  factor := P.factor⁻¹
  pos := inv_pos.mpr P.pos
  dot x y := by
    have he := P.dot (P.L.symm x) (P.L.symm y)
    rw [P.L.apply_symm_apply,P.L.apply_symm_apply] at he
    rw [he,inv_mul_cancel_left₀ P.pos.ne']

@[simp] theorem symm_act (x : Space d) : P.symm.act (P.act x) = x := by
  simp [act,symm]

@[simp] theorem act_symm (x : Space d) : P.act (P.symm.act x) = x := by
  simp [act,symm]

@[simp] theorem symm_symm : P.symm.symm = P := by simp [symm]

theorem diff (x y : Space d) : P.act x - P.act y = P.L (x-y) := by
  rw [act,act,add_sub_add_right_eq_sub,map_sub]

theorem square (x : Space d) : r2 (P.L x) = P.factor * r2 x := by
  rw [← vdot_self,P.dot,vdot_self]

theorem act_bound (x : Space d) : r2 (P.act x) ≤ 2*(P.factor * r2 x + r2 P.offset) := by
  rw [← P.square]
  simp only [r2,act,Pi.add_apply,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (P.L x i - P.offset i)]

@[fun_prop] theorem smooth : ContDiff ℝ ∞ P.act :=
  P.L.contDiff.add contDiff_const

@[fun_prop] theorem continuous : Continuous P.act := P.smooth.continuous

@[fun_prop] theorem measurable : Measurable P.act := P.continuous.measurable

theorem embedding : MeasurableEmbedding P.act := P.homeo.toMeasurableEquiv.measurableEmbedding

theorem compact {φ : Space d → ℝ} (hc : HasCompactSupport φ) :
    HasCompactSupport (φ ∘ P.act) := hc.comp_homeomorph P.homeo

theorem hasFDeriv (x : Space d) : HasFDerivAt P.act P.L.toContinuousLinearMap x :=
  P.L.hasFDerivAt.add_const P.offset

def entry (i j : Fin d) := P.L (e j) i

theorem coord (i : Fin d) (x : Space d) : (∑ j, P.entry i j * x j) = P.L x i := by
  have he := congrFun (expand_linear P.L.toLinearEquiv.toLinearMap x) i
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,entry,mul_comm] using! he

theorem dual (i j : Fin d) : P.entry i j = P.factor * P.L.symm (e i) j := by
  have he := P.dot (e j) (P.L.symm (e i))
  rw [P.L.apply_symm_apply,vdot_basis,vdot_basis_left] at he
  exact he

theorem rows (i j : Fin d) : (∑ k, P.entry i k * P.entry j k) =
    if i = j then P.factor else 0 := by
  simp_rw [P.dual j,mul_left_comm (P.entry i _) P.factor,← Finset.mul_sum,P.coord,
    P.L.apply_symm_apply]
  by_cases h : i = j <;> simp [e,h,Ne.symm]

theorem tensor_both (x v : Space d) (a : ℝ) :
    tensorForm (P.L x) (a • P.L v) = (a*P.factor)^2 * tensorForm x v := by
  rw [tensor_dot,tensor_dot,r2_smul,P.square,P.square]
  have he : vdot (P.L x) (a • P.L v) = a*P.factor * vdot x v := by
    simpa only [one_smul,one_mul,P.dot,mul_assoc] using vdot_smul (P.L x) (P.L v) 1 a
  rw [he]
  ring

def jac : ℝ := |(LinearMap.det P.L.toLinearEquiv.toLinearMap)⁻¹|

theorem det_ne : LinearMap.det P.L.toLinearEquiv.toLinearMap ≠ 0 := by
  rw [← LinearEquiv.coe_det P.L.toLinearEquiv]
  exact Units.ne_zero _

theorem jac_pos : 0 < P.jac := abs_pos.mpr (inv_ne_zero P.det_ne)

theorem jac_symm : P.symm.jac = P.jac⁻¹ := by
  unfold jac
  change |(LinearMap.det P.L.toLinearEquiv.symm.toLinearMap)⁻¹| = _
  rw [LinearEquiv.det_coe_symm,abs_inv,abs_inv]

theorem volume_map : (volume : Measure (Space d)).map P.act = ENNReal.ofReal P.jac • volume := by
  have hm : Measurable (fun x : Space d => x + P.offset) := by fun_prop
  change volume.map ((fun x => x + P.offset) ∘ P.L.toLinearEquiv.toLinearMap) = _
  have hL : Measurable P.L.toLinearEquiv.toLinearMap := P.L.continuous.measurable
  rw [← Measure.map_map hm hL,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume P.det_ne,
    Measure.map_smul _ hm.aemeasurable,(measurePreserving_add_right volume P.offset).map_eq]
  rfl

end Similarity
end
end Landau.Velocity
