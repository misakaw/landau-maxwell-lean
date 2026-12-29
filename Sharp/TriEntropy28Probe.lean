module
public import Sharp.TriEntropy28Values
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

variable {C P : Fin n → TriGauss.Mat} {Y H V : Fin n → Point3}

def observation (w : Fin n → ℝ) (C : Fin n → TriGauss.Mat) (Y : Fin n → Point3) :=
  observedNegativeScore3 w (kernel C Y) (field C Y)

def probe (Q : TriGauss.Mat) (Y H : Point3) (p : Point3 → Point3) :=
  ∫ X, normal Q Y X * dot3 H (p X)

def response (Q : TriGauss.Mat) (Y H V : Point3) (p : Point3 → Point3) :=
  ∫ X, normal Q Y X * (scoreQuadratic Q Y V 0 X * dot3 H (p X))

theorem probe_scale (Q : TriGauss.Mat) (Y H : Point3) (p : Point3 → Point3) (a : ℝ) :
    probe Q Y (a • H) p = a*probe Q Y H p := by
  unfold probe
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with X
  simp only [dot3,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Proper.obs_growth (h : Proper w C) (Y : Fin n → Point3) (j : Fin 3) :
    HasPolynomialGrowth3 (fun X => observation w C Y X j) 1 := by
  have hr := h.regular Y
  exact (posterior_hasPolynomialGrowth3 w (kernel C Y) (fun i X => field C Y i X j)
    1 hr.pos (fun i => hr.scoreBound i j)).neg

theorem Proper.probe_mean (h : Proper w C) (Y : Fin n → Point3) (H : Point3) (i : Fin n) :
    Mean volume (probe (C i) (Y i) H (observation w C Y))
      (fun X => kernel C Y i X * dot3 H (observation w C Y X)) := by
  have hr := h.regular Y
  exact ⟨integrable_product_of_envelope_growth3 (hr.tail i)
    (HasPolynomialGrowth3.dot (hf:=h.obs_growth Y))
    ((hr.smooth i).mul (Bayes.Regular.obs3 hr H)).continuous.aestronglyMeasurable, rfl⟩

theorem Proper.response_mean (h : Proper w C) (Y V : Fin n → Point3) (H : Point3)
    (i : Fin n) :
    Mean volume (response (C i) (Y i) H (V i) (observation w C Y))
      (fun X => kernel C Y i X * (tang C Y V 0 i X * dot3 H (observation w C Y X))) := by
  have hr := h.tang_regular Y V zero_symmetric
  exact ⟨integrable_product_of_envelope_growth3 (hr.tail i)
    ((hr.speedBound i).mul (HasPolynomialGrowth3.dot (hf:=h.obs_growth Y)))
    ((hr.smooth i).mul ((hr.speedSmooth i).mul
      (Bayes.Regular.obs3 hr H))).continuous.aestronglyMeasurable, rfl⟩

theorem Proper.action_eq (h : Proper w C) (Y H : Fin n → Point3) :
    action w C Y H =
      ∑ i, w i * probe (C i) (Y i) (H i) (observation w C Y) := by
  have ht := Mean.univ fun i => (h.probe_mean Y (H i) i).scale (w i)
  refine (ht.congr (g:=firstTerm3 w (kernel C Y) H (field C Y)) ?_).value
  intro X
  simp only [observation,firstTerm3,numerator,mul_assoc]

theorem Proper.bias_eq (h : Proper w C) (Y H V : Fin n → Point3) :
    bias w C Y H V =
      ∑ i, w i * response (C i) (Y i) (H i) (V i) (observation w C Y) := by
  have ht := Mean.univ fun i => (h.response_mean Y V (H i) i).scale (w i)
  refine (ht.congr (g:=secondTerm3 w (kernel C Y) H (field C Y) (tang C Y V 0)) ?_).value
  intro X
  simp only [observation,secondTerm3,numerator,mul_assoc]

#print axioms Proper.action_eq
#print axioms Proper.bias_eq

end TriEntropy
end
end Landau.Sharp
