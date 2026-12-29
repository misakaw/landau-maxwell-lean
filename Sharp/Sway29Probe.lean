module
public import Sharp.Sway29Values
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

variable {C P : Fin n → (Mat d)} {Y H V : Fin n → Space d}

def observation (w : Fin n → ℝ) (C : Fin n → (Mat d)) (Y : Fin n → Space d) :=
  observedNegativeScoreD w (kernel C Y) (field C Y)

def probe (Q : Mat d) (Y H : Space d) (p : Space d → Space d) :=
  ∫ X, normal Q Y X * dotD H (p X)

def response (Q : Mat d) (Y H V : Space d) (p : Space d → Space d) :=
  ∫ X, normal Q Y X * (scoreQuadratic Q Y V 0 X * dotD H (p X))

theorem probe_scale (Q : Mat d) (Y H : Space d) (p : Space d → Space d) (a : ℝ) :
    probe Q Y (a • H) p = a*probe Q Y H p := by
  unfold probe
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with X
  simp only [dotD,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Proper.obs_growth (h : Proper w C) (Y : Fin n → Space d) (j : Fin d) :
    HasPolynomialGrowthD (fun X => observation w C Y X j) 1 := by
  have hr := h.regular Y
  exact (posterior_hasPolynomialGrowthD w (kernel C Y) (fun i X => field C Y i X j)
    1 hr.pos (fun i => hr.scoreBound i j)).neg

theorem Proper.probe_mean (h : Proper w C) (Y : Fin n → Space d) (H : Space d) (i : Fin n) :
    Mean volume (probe (C i) (Y i) H (observation w C Y))
      (fun X => kernel C Y i X * dotD H (observation w C Y X)) := by
  have hr := h.regular Y
  exact ⟨integrable_product_of_envelope_growthD (hr.tail i)
    (HasPolynomialGrowthD.dot (hf:=h.obs_growth Y))
    ((hr.smooth i).mul (Bayes.Regular.obsD hr H)).continuous.aestronglyMeasurable, rfl⟩

theorem Proper.response_mean (h : Proper w C) (Y V : Fin n → Space d) (H : Space d)
    (i : Fin n) :
    Mean volume (response (C i) (Y i) H (V i) (observation w C Y))
      (fun X => kernel C Y i X * (tang C Y V 0 i X * dotD H (observation w C Y X))) := by
  have hr := h.tang_regular Y V zero_symmetric
  exact ⟨integrable_product_of_envelope_growthD (hr.tail i)
    ((hr.speedBound i).mul (HasPolynomialGrowthD.dot (hf:=h.obs_growth Y)))
    ((hr.smooth i).mul ((hr.speedSmooth i).mul
      (Bayes.Regular.obsD hr H))).continuous.aestronglyMeasurable, rfl⟩

theorem Proper.action_eq (h : Proper w C) (Y H : Fin n → Space d) :
    action w C Y H =
      ∑ i, w i * probe (C i) (Y i) (H i) (observation w C Y) := by
  have ht := Mean.univ fun i => (h.probe_mean Y (H i) i).scale (w i)
  refine (ht.congr (g:=firstTermD w (kernel C Y) H (field C Y)) ?_).value
  intro X
  simp only [observation,firstTermD,numerator,mul_assoc]

theorem Proper.bias_eq (h : Proper w C) (Y H V : Fin n → Space d) :
    bias w C Y H V =
      ∑ i, w i * response (C i) (Y i) (H i) (V i) (observation w C Y) := by
  have ht := Mean.univ fun i => (h.response_mean Y V (H i) i).scale (w i)
  refine (ht.congr (g:=secondTermD w (kernel C Y) H (field C Y) (tang C Y V 0)) ?_).value
  intro X
  simp only [observation,secondTermD,numerator,mul_assoc]

#print axioms Proper.action_eq
#print axioms Proper.bias_eq

end Sway
end
end Landau.Sharp
