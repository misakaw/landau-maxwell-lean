module
public import Sharp.Arc28Density
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open AngleMix

def reframe (u v : ℝ) (C X : Point2) : Point2 := ![u*(X 0-C 0),v*(X 1-C 1)]

def diagonal (hu : 0 < u) (hv : 0 < v) : Point2 ≃L[ℝ] Point2 :=
  (Sym.lowerEquiv u 0 (u*v) hu (mul_pos hu hv)).toContinuousLinearEquiv

theorem diagonal_apply (hu : 0 < u) (hv : 0 < v) (X : Point2) :
    diagonal hu hv X = ![u*X 0,v*X 1] := by
  change Sym.lowerMap u 0 (u*v) X = _
  unfold Sym.lowerMap
  rw [zero_mul,zero_add,mul_assoc,mul_div_cancel_left₀ _ hu.ne']

theorem diagonal_det (hu : 0 < u) (hv : 0 < v) :
    LinearMap.det (diagonal hu hv).toLinearEquiv.toLinearMap = u*v := by
  rw [← LinearMap.det_toMatrix',Matrix.det_fin_two]
  change diagonal hu hv (Pi.single 0 1) 0 * diagonal hu hv (Pi.single 1 1) 1 -
    diagonal hu hv (Pi.single 1 1) 0 * diagonal hu hv (Pi.single 0 1) 1 = _
  simp [diagonal_apply]

theorem integral_reframe (hu : 0 < u) (hv : 0 < v) (C : Point2) (f : Point2 → ℝ) :
    (∫ X, f (reframe u v C X)) = (u*v)⁻¹ * ∫ X, f X := by
  let L := diagonal hu hv
  have hL : LinearMap.det L.toLinearEquiv.toLinearMap ≠ 0 :=
    (diagonal_det hu hv).trans_ne (mul_pos hu hv).ne'
  have hm : Measure.map L volume = ENNReal.ofReal ((u*v)⁻¹) • volume := by
    change Measure.map L.toLinearEquiv.toLinearMap volume = _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hL,
      show LinearMap.det L.toLinearEquiv.toLinearMap = u*v from diagonal_det hu hv,
      abs_of_pos (inv_pos.mpr (mul_pos hu hv))]
  have he : (fun X => f (reframe u v C X)) = fun X => (f ∘ L) (X-C) := by
    funext X
    simp only [Function.comp_apply,L,diagonal_apply,reframe,Pi.sub_apply]
  rw [he,integral_sub_right_eq_self]
  change (∫ X, f (L.toHomeomorph X)) = _
  have hm' : Measure.map L.toHomeomorph volume = ENNReal.ofReal ((u*v)⁻¹) • volume := hm
  rw [← L.toHomeomorph.measurableEmbedding.integral_map,hm',integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr (mul_pos hu hv)).le,smul_eq_mul]

theorem normal_reframe (P : Sym) (hu : 0 < u) (hv : 0 < v) (C Y X : Point2) :
    (P.stretch u v).normal (reframe u v C Y) (reframe u v C X) = (u*v)⁻¹ * P.normal Y X := by
  have ha := Sym.form_stretch P hu.ne' hv.ne' 1 (X 0-Y 0) (X 1-Y 1)
  have hb (l t : ℝ) : P.prec.form l t = P.adj.form l t / P.det := by
    unfold Sym.prec Sym.times Sym.form
    ring
  simp only [div_one,one_pow,mul_one,← hb] at ha
  simp only [Sym.normal,reframe,Matrix.cons_val_zero,Matrix.cons_val_one,
    ← mul_sub,sub_sub_sub_cancel_right,ha,Sym.det_stretch,
    Real.sqrt_mul (sq_nonneg (u*v)),Real.sqrt_sq (mul_pos hu hv).le]
  ring

#print axioms integral_reframe
#print axioms normal_reframe

end Arc

end
end Landau.Sharp
