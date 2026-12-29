module
public import Sharp.TriEntropy28Density
public import Sharp.TriEntropy28Ratio
public import Sharp.TriMoment28Launch
public import Sharp.TriMoment28Trace
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

open TriMoment.Rotation
variable {s : ℝ} {P : TriGauss.Mat} {C : Fin n → TriGauss.Mat}

def linearChart (s : ℝ) (b X : Point3) : Point3 := scaleInv s *ᵥ (X-b)

theorem det_forward (hs : 0 < s) : (scaleMat s).det = s^2 := by
  simp [scaleMat,Matrix.det_diagonal,factorAt,Fin.prod_univ_succ]
  linear_combination s * Real.sq_sqrt hs.le

theorem det_back (hs : 0 < s) : (scaleInv s).det = (s^2)⁻¹ := by
  have hh := congrArg Matrix.det (scale_mul_inv hs)
  rw [Matrix.det_mul,det_forward hs,Matrix.det_one] at hh
  apply mul_left_cancel₀ (show s^2 ≠ 0 by positivity)
  exact hh.trans (mul_inv_cancel₀ (show s^2 ≠ 0 by positivity)).symm

theorem det_cov (hs : 0 < s) (hp : P.PosDef) :
    Real.sqrt (rescale s P).det = Real.sqrt P.det/(s^2) := by
  rw [rescale,Matrix.det_mul,Matrix.det_mul,det_back hs,
    show (s^2)⁻¹ * P.det * (s^2)⁻¹ = P.det/(s^2)^2 by ring,
    Real.sqrt_div hp.det_pos.le,Real.sqrt_sq (sq_nonneg s)]

theorem bill_chart (hs : 0 < s) (hp : P.PosDef) (v : Point3) :
    halfBill (rescale s P) (scaleInv s *ᵥ v) = halfBill P v := by
  rw [halfBill,halfBill,inv_rescale hs hp,← quad_scale,rescale_lift hs]

theorem normal_chart (hs : 0 < s) (hp : P.PosDef) (b Y X : Point3) :
    normal (rescale s P) (linearChart s b Y) (linearChart s b X) =
      s^2 * normal P Y X := by
  have hh := bill_chart hs hp (X-Y)
  unfold halfBill at hh
  have he := congrArg Neg.neg hh
  rw [normal,normal,det_cov hs hp,linearChart,linearChart,← Matrix.mulVec_sub,sub_sub_sub_cancel_right,
    neg_div,he,← neg_div]
  have hd := Real.sqrt_pos.mpr hp.det_pos
  field_simp

theorem Proper.chart (h : Proper w C) (hs : 0 < s) :
    Proper w (fun i => rescale s (C i)) :=
  ⟨h.wt,h.tot,fun i => rescale_pos hs (h.spd i)⟩

theorem Proper.law_chart (h : Proper w C) (hs : 0 < s)
    (b : Point3) (Y : Fin n → Point3) (X : Point3) :
    law w (fun i => rescale s (C i)) (fun i => linearChart s b (Y i)) (linearChart s b X) =
      s^2 * law w C Y X := by
  unfold law density kernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [normal_chart hs (h.spd i)]
  ring

#print axioms bill_chart
#print axioms Proper.law_chart

end TriEntropy
end
end Landau.Sharp
