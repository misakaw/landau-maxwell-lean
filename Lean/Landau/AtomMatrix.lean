module

public import Landau.AtomConditional

@[expose] public section

/-! Anisotropic coordinates and the exact logarithmic volume factor. -/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}


def toAtom (μ : Measure (Space d)) (z : Space d) (h : ℝ) (v : Space d) : Space d :=
  fun i => (v i - z i) / width μ h i

def jac (μ : Measure (Space d)) (h : ℝ) := ∏ i, width μ h i
def dimension (μ : Measure (Space d)) : ℝ :=
  if ∃ i, diffusivity μ i = 0 then (d:ℝ)+1 else d

@[fun_prop] theorem toAtom_cont (μ : Measure (Space d)) (z : Space d) (h : ℝ) :
    Continuous (toAtom μ z h) := by unfold toAtom; fun_prop

theorem to_from (μ : Measure (Space d)) (z : Space d) (hh : 0 < h) (x : Space d) :
    toAtom μ z h (fromAtom μ z h x) = x := by
  ext i
  simp only [toAtom,fromAtom,stretch,Pi.add_apply,add_sub_cancel_left]
  exact mul_div_cancel_left₀ _ (width_pos μ hh i).ne'

theorem from_to (μ : Measure (Space d)) (z : Space d) (hh : 0 < h) (x : Space d) :
    fromAtom μ z h (toAtom μ z h x) = x := by
  ext i
  simp only [toAtom,fromAtom,stretch,Pi.add_apply]
  rw [mul_div_cancel₀ _ (width_pos μ hh i).ne',add_sub_cancel]

def homeo (μ : Measure (Space d)) (z : Space d) (hh : 0 < h) : Space d ≃ₜ Space d where
  toFun := fromAtom μ z h
  invFun := toAtom μ z h
  left_inv := to_from μ z hh
  right_inv := from_to μ z hh
  continuous_toFun := (fromAtom_smooth μ z h).continuous
  continuous_invFun := toAtom_cont μ z h

theorem from_embedding (μ : Measure (Space d)) (z : Space d) (hh : 0 < h) :
    MeasurableEmbedding (fromAtom μ z h) := (homeo μ z hh).toMeasurableEquiv.measurableEmbedding

theorem jac_pos (μ : Measure (Space d)) (hh : 0 < h) : 0 < jac μ h :=
  Finset.prod_pos (fun i _ => width_pos μ hh i)

theorem log_jac (hs : Standard μ) (hd : 2 ≤ d) (hh : 0 < h) :
    Real.log (jac μ h) = dimension μ / 2 * Real.log h := by
  rw [jac,Real.log_prod (fun i _ => (width_pos μ hh i).ne')]
  unfold dimension
  split
  · rename_i he
    obtain ⟨j,hj⟩ := he
    have he (i : Fin d) :
        Real.log (width μ h i) = Real.log h/2 + if i = j then Real.log h/2 else 0 := by
      rcases eq_or_ne i j with rfl|hij
      · simp only [width,hj,ite_true,add_halves]
      · simp only [width,(axis_variance hs hd hij hj).2,hij,ite_false,Real.log_sqrt hh.le,add_zero]
    simp_rw [he]
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ j)]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  · rename_i he
    push Not at he
    simp only [width,he,ite_false,Real.log_sqrt hh.le,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    ring

def diagonalMap (μ : Measure (Space d)) (h : ℝ) :=
  Matrix.mulVecLin (Matrix.diagonal (width μ h))

theorem diagonal_eq (μ : Measure (Space d)) (h : ℝ) :
    stretch μ h = (diagonalMap μ h : Space d → Space d) := by
  ext x i
  rw [diagonalMap,Matrix.mulVecLin_apply,Matrix.mulVec_diagonal]
  rfl

theorem diagonal_det (μ : Measure (Space d)) (h : ℝ) :
    LinearMap.det (diagonalMap μ h) = jac μ h := by
  rw [diagonalMap,Matrix.det_mulVecLin,Matrix.det_diagonal,jac]

theorem volume_map (μ : Measure (Space d)) (z : Space d) (hh : 0 < h) :
    (volume : Measure (Space d)).map (fromAtom μ z h) =
      ENNReal.ofReal (jac μ h)⁻¹ • volume := by
  have hL := (stretch_smooth μ h).continuous.measurable
  have hm : Measurable (fun x : Space d => z + x) := by fun_prop
  have hp := jac_pos μ hh
  change volume.map ((fun x => z + x) ∘ stretch μ h) = _
  rw [← Measure.map_map hm hL,diagonal_eq,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume ((diagonal_det μ h).trans_ne hp.ne'),
    diagonal_det,abs_of_pos (inv_pos.mpr hp),Measure.map_smul _ hm.aemeasurable,
    (measurePreserving_add_left volume z).map_eq]

theorem integral_scale (μ : Measure (Space d)) (z : Space d) (hh : 0 < h) (f : Space d → ℝ) :
    (∫ x, jac μ h * f (fromAtom μ z h x)) = ∫ x, f x := by
  have hp := jac_pos μ hh
  rw [integral_const_mul,← (from_embedding μ z hh).integral_map,volume_map μ z hh,
    integral_smul_measure,ENNReal.toReal_ofReal (inv_pos.mpr hp).le,smul_eq_mul,
    mul_inv_cancel_left₀ hp.ne']

theorem integrable_scale (μ : Measure (Space d)) (z : Space d) (hh : 0 < h)
    {f : Space d → ℝ} (hi : Integrable f) :
    Integrable (fun x => jac μ h * f (fromAtom μ z h x)) := by
  apply Integrable.const_mul
  apply (from_embedding μ z hh).integrable_map_iff.mp
  rw [volume_map μ z hh]
  exact hi.smul_measure ENNReal.ofReal_ne_top

end
end Landau.Velocity.Atom
