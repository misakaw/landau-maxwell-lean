module
public import Sharp.Sway29Frame
public import Sharp.Sway29Probe
public import Landau.WalkAffine
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Sway
open Flex AngleMix
variable {d : ℕ}
variable {n : ℕ} {w : Fin n → ℝ}

section

variable {L : Space d} {Q : Mat d} {C : Fin n → (Mat d)}

def changeVec (L X : Space d) := Matrix.diagonal L *ᵥ X
def changeCov (L : Space d) (Q : Mat d) := Matrix.diagonal L * Q * Matrix.diagonal L

theorem change_coord (L X : Space d) (j : Fin d) : changeVec L X j = L j * X j :=
  Matrix.mulVec_diagonal _ _ _

theorem change_entry (L : Space d) (Q : Mat d) (j k : Fin d) :
    changeCov L Q j k = L j * Q j k * L k := by
  rw [changeCov,Matrix.mul_diagonal,Matrix.diagonal_mul]

theorem change_inj (hl : ∀ i, 0 < L i) : Function.Injective (changeVec L) := by
  intro x y h
  funext j
  have he := congrFun h j
  rw [change_coord,change_coord] at he
  exact mul_left_cancel₀ (hl j).ne' he

theorem change_spd (hl : ∀ i, 0 < L i) (h : Q.PosDef) : (changeCov L Q).PosDef := by
  have hh : Function.Injective (Matrix.diagonal L).mulVec := change_inj hl
  simpa [changeCov] using h.conjTranspose_mul_mul_same hh

theorem Proper.change (h : Proper w C) (hl : ∀ i, 0 < L i) :
    Proper w (fun i => changeCov L (C i)) :=
  ⟨h.wt,h.tot,fun i => change_spd hl (h.spd i)⟩

theorem change_symm (h : Q.IsSymm) (L : Space d) : (changeCov L Q).IsSymm := by
  show (changeCov L Q)ᵀ = _
  rw [changeCov,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.diagonal_transpose,h.eq,
    Matrix.mul_assoc]

theorem change_score (hl : ∀ i, 0 < L i) (h : Q.PosDef) (Y X : Space d) :
    changeVec L (score (changeCov L Q) (changeVec L Y) (changeVec L X)) =
      score Q Y X := by
  let Z := score (changeCov L Q) (changeVec L Y) (changeVec L X)
  have hz : changeVec L (Q *ᵥ changeVec L Z) = changeVec L (X-Y) := by
    change Matrix.diagonal L *ᵥ (Q *ᵥ (Matrix.diagonal L *ᵥ Z)) = _
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
    change changeCov L Q *ᵥ ((changeCov L Q)⁻¹ *ᵥ (changeVec L X - changeVec L Y)) = _
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (change_spd hl h).det_pos.ne'),Matrix.one_mulVec]
    exact (Matrix.mulVec_sub _ _ _).symm
  have hh := congrArg (Matrix.mulVec Q⁻¹) (change_inj hl hz)
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'),
    Matrix.one_mulVec] at hh
  exact hh

#print axioms change_score
end

section

variable {L : Space d} {Q : Mat d} {C : Fin n → (Mat d)}

theorem change_det (hl : ∀ i, 0 < L i) : 0 < (Matrix.diagonal L).det := by
  rw [Matrix.det_diagonal]
  exact Finset.prod_pos fun i _ => hl i

theorem change_pair (L V S : Space d) : dotD (changeVec L V) S = dotD V (changeVec L S) := by
  unfold dotD
  apply Finset.sum_congr rfl
  intro j _
  rw [change_coord,change_coord]
  ring

theorem change_normal (hl : ∀ i, 0 < L i) (h : Q.PosDef) (Y X : Space d) :
    normal (changeCov L Q) (changeVec L Y) (changeVec L X) =
      (Matrix.diagonal L).det⁻¹ * normal Q Y X := by
  have he : vdot (changeVec L X - changeVec L Y)
      (score (changeCov L Q) (changeVec L Y) (changeVec L X)) =
      vdot (X-Y) (score Q Y X) := by
    rw [show changeVec L X - changeVec L Y = changeVec L (X-Y) from
      (Matrix.mulVec_sub _ _ _).symm]
    exact (change_pair _ _ _).trans (congrArg (dotD (X-Y)) (change_score hl h Y X))
  have hd : Real.sqrt (changeCov L Q).det = (Matrix.diagonal L).det * Real.sqrt Q.det := by
    rw [changeCov,Matrix.det_mul,Matrix.det_mul,show (Matrix.diagonal L).det * Q.det *
        (Matrix.diagonal L).det = (Matrix.diagonal L).det^2 * Q.det by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (change_det hl).le]
  unfold score at he
  unfold normal
  rw [hd,he]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

open scoped ENNReal

theorem diagonal_integral (hl : ∀ i, 0 < L i) (f : Space d → ℝ) (hf : Continuous f) :
    (∫ X, f (changeVec L X)) = (Matrix.diagonal L).det⁻¹ * ∫ X, f X := by
  let A := Matrix.diagonal L
  have ha := change_det hl
  have hmap : Measure.map A.mulVecLin (volume : Measure (Space d)) =
      ENNReal.ofReal A.det⁻¹ • volume := by
    simpa only [abs_of_pos (inv_pos.mpr ha)] using Real.map_matrix_volume_pi_eq_smul_volume_pi ha.ne'
  change (∫ X, f (A.mulVecLin X)) = _
  rw [← integral_map (by fun_prop : AEMeasurable A.mulVecLin volume) hf.aestronglyMeasurable,
    hmap,integral_smul_measure,ENNReal.toReal_ofReal (inv_pos.mpr ha).le,smul_eq_mul]

#print axioms change_normal
#print axioms diagonal_integral
end

section

variable {L : Space d} {Q : Mat d} {C : Fin n → (Mat d)}

theorem Proper.change_law (h : Proper w C) (hl : ∀ i, 0 < L i) (Y : Fin n → Space d) (X : Space d) :
    law w (fun i => changeCov L (C i)) (fun i => changeVec L (Y i)) (changeVec L X) =
      (Matrix.diagonal L).det⁻¹ * law w C Y X := by
  unfold law density kernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [change_normal hl (h.spd i)]
  ring

theorem Proper.change_observation (h : Proper w C) (hl : ∀ i, 0 < L i)
    (Y : Fin n → Space d) (X : Space d) :
    changeVec L (observation w (fun i => changeCov L (C i))
      (fun i => changeVec L (Y i)) (changeVec L X)) = observation w C Y X := by
  let P := fun i => changeCov L (C i)
  let Z := fun i => changeVec L (Y i)
  let D := (Matrix.diagonal L).det⁻¹
  have hd : D ≠ 0 := (inv_pos.mpr (change_det hl)).ne'
  funext j
  rw [change_coord]
  let U (B : Fin n → (Mat d)) (F : Fin n → Space d) (R : Space d) :=
    numerator w (kernel B F) (fun i A => field B F i A j) R
  have hu : L j * U P Z (changeVec L X) = D * U C Y X := by
    unfold U numerator kernel field P Z D
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hi := congrFun (change_score hl (h.spd i) (Y i) X) j
    rw [change_coord] at hi
    dsimp only
    rw [change_normal hl (h.spd i),← hi]
    ring
  change L j * -(U P Z (changeVec L X) / law w P Z (changeVec L X)) =
    -(U C Y X / law w C Y X)
  rw [mul_neg,← mul_div_assoc,hu,h.change_law hl, mul_div_mul_left _ _ hd]

#print axioms Proper.change_observation
end

section

variable {L : Space d} {Q : Mat d} {C : Fin n → (Mat d)}

theorem Proper.change_probe (h : Proper w C) (hl : ∀ i, 0 < L i)
    (Y : Fin n → Space d) (H : Space d) (i : Fin n) :
    probe (changeCov L (C i)) (changeVec L (Y i)) (changeVec L H)
      (observation w (fun j => changeCov L (C j)) (fun j => changeVec L (Y j))) =
    probe (C i) (Y i) H (observation w C Y) := by
  let P := fun i => changeCov L (C i)
  let Z := fun i => changeVec L (Y i)
  let f (X : Space d) := normal (P i) (Z i) X * dotD (changeVec L H) (observation w P Z X)
  have hr := (h.change hl).regular Z
  have hf : Continuous f :=
    ((hr.smooth i).mul (Bayes.Regular.obsD hr (changeVec L H))).continuous
  have ht := diagonal_integral hl f hf
  have he (X : Space d) : f (changeVec L X) =
      (Matrix.diagonal L).det⁻¹ * (normal (C i) (Y i) X * dotD H (observation w C Y X)) := by
    unfold f P Z
    rw [change_normal hl (h.spd i),change_pair,h.change_observation hl,mul_assoc]
  simp_rw [he] at ht
  rw [integral_const_mul] at ht
  exact mul_left_cancel₀ (inv_pos.mpr (change_det hl)).ne' ht.symm

theorem Proper.change_action (h : Proper w C) (hl : ∀ i, 0 < L i)
    (Y H : Fin n → Space d) :
    action w (fun i => changeCov L (C i)) (fun i => changeVec L (Y i))
      (fun i => changeVec L (H i)) = action w C Y H := by
  rw [(h.change hl).action_eq,h.action_eq]
  exact Finset.sum_congr rfl fun i _ => congrArg (w i * ·) (h.change_probe hl Y (H i) i)

#print axioms Proper.change_action
end

end Sway
end
end Landau.Sharp
