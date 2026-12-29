module
public import Sharp.TriEntropy28Chart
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
open scoped ENNReal
variable {s : ℝ} {C : Fin n → TriGauss.Mat}

theorem integral_chart (hs : 0 < s) (b : Point3) (f : Point3 → ℝ)
    (hf : Continuous f) :
    (∫ X : Point3, f (linearChart s b X)) = s^2 * ∫ X, f X := by
  let A := scaleInv s
  have ha : A.det = (s^2)⁻¹ := det_back hs
  have hp : 0 < A.det := by rw [ha];positivity
  have hmap : Measure.map A.mulVecLin (volume : Measure Point3) =
      ENNReal.ofReal (s^2) • volume := by
    simpa only [ha,inv_inv,abs_of_nonneg (sq_nonneg s)] using Real.map_matrix_volume_pi_eq_smul_volume_pi hp.ne'
  calc
    (∫ X : Point3, f (linearChart s b X)) =
        ∫ X : Point3, f (A *ᵥ X) := by
      simp only [linearChart,sub_eq_add_neg]
      exact integral_add_right_eq_self (fun X => f (A *ᵥ X)) (-b)
    _ = ∫ X : Point3, f X ∂Measure.map A.mulVecLin volume := by
      symm
      exact integral_map (by fun_prop) hf.aestronglyMeasurable
    _ = _ := by
      rw [hmap,integral_smul_measure]
      simp [ENNReal.toReal_ofReal (sq_nonneg s)]

theorem Proper.entropy_chart (h : Proper w C) (hs : 0 < s)
    (b : Point3) (Y : Fin n → Point3) :
    entropy w (fun i => rescale s (C i)) (fun i => linearChart s b (Y i)) =
      entropy w C Y + Real.log (s^2) := by
  let P := fun i => rescale s (C i)
  let Z := fun i => linearChart s b (Y i)
  have he : Continuous (entropyIntegrand (law w P Z)) := by
    have hc := ((h.chart hs).smooth Z).continuous
    exact hc.mul (hc.log (fun X => ((h.chart hs).pos Z X).ne'))
  have hh := integral_chart hs b _ he
  have hx (X : Point3) : entropyIntegrand (law w P Z) (linearChart s b X) =
      s^2 * (entropyIntegrand (law w C Y) X + Real.log (s^2)*law w C Y X) := by
    rw [entropyIntegrand,entropyIntegrand,h.law_chart hs,Real.log_mul
      (show s^2 ≠ 0 by positivity) (h.pos _ _).ne']
    ring
  simp_rw [hx] at hh
  rw [integral_const_mul,integral_add (h.entropy_integrable Y)
    ((h.integrable Y).const_mul _),integral_const_mul,h.integral,mul_one] at hh
  exact mul_left_cancel₀ (show s^2 ≠ 0 by positivity) hh.symm

#print axioms Proper.entropy_chart

end TriEntropy
end
end Landau.Sharp
