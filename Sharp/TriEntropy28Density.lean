module
public import Sharp.TriEntropy28Gibbs
public import Landau.EntropyContinuity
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

variable {C : Fin n → TriGauss.Mat}

def entropy (w : Fin n → ℝ) (C : Fin n → TriGauss.Mat) (Y : Fin n → Point3) :=
  ∫ X, entropyIntegrand (law w C Y) X

namespace Proper

theorem smooth (h : Proper w C) (Y : Fin n → Point3) :
    ContDiff ℝ ∞ (law w C Y) := by
  unfold law density
  exact ContDiff.sum fun i _ => contDiff_const.mul ((h.regular Y).smooth i)

theorem integrable (h : Proper w C) (Y : Fin n → Point3) : Integrable (law w C Y) := by
  unfold law density kernel
  exact integrable_finsetSum Finset.univ (fun i _ => (normal_integrable (h.spd i) (Y i)).const_mul (w i))

theorem integral (h : Proper w C) (Y : Fin n → Point3) :
    (∫ X, law w C Y X) = 1 := by
  unfold law density kernel
  rw [integral_finsetSum _ (fun i _ => (normal_integrable (h.spd i) (Y i)).const_mul (w i))]
  simp only [integral_const_mul,fun i => normal_integral (h.spd i),mul_one,h.tot]

theorem bound (h : Proper w C) (Y : Fin n → Point3) :
    ∃ B, ∀ X, law w C Y X ≤ B := by
  have he := (h.regular Y).tail
  unfold HasGaussianEnvelope3 at he
  choose a b ha hb hu using he
  refine ⟨∑ i, w i * b i,fun X => ?_⟩
  unfold law density
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (h.wt i)
  have hv := hu i X
  rw [Real.norm_eq_abs] at hv
  have ht := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (ha i).le) (r2_nonneg X))
  exact (le_abs_self _).trans (hv.trans (mul_le_of_le_one_right (hb i) ht))

theorem second (h : Proper w C) (Y : Fin n → Point3) :
    Integrable (fun X => r2 X * law w C Y X) := by
  have hg : HasPolynomialGrowth3 (fun X => r2 X) 1 := by
    refine ⟨1,by norm_num,fun X => ?_⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (r2_nonneg X),pow_one,one_mul]
    exact le_add_of_nonneg_left zero_le_one
  have hc : Continuous (fun X : Point3 => r2 X) := by unfold r2;fun_prop
  simp only [law,density,Finset.mul_sum]
  apply integrable_finsetSum
  intro i _
  have hi := integrable_product_of_envelope_growth3 ((h.regular Y).tail i) hg
    ((((h.regular Y).smooth i).continuous.mul hc).aestronglyMeasurable)
  convert hi.const_mul (w i) using 1
  funext X
  ring

theorem square (h : Proper w C) (Y : Fin n → Point3) :
    Integrable (fun X => (law w C Y X)^(2:ℝ)) := by
  obtain ⟨B,hb⟩ := h.bound Y
  simp only [Real.rpow_two]
  exact ((h.integrable Y).const_mul B).mono'
    (((h.smooth Y).continuous.pow 2).aestronglyMeasurable)
    (Eventually.of_forall fun X => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
      exact mul_le_mul_of_nonneg_right (hb X) (h.pos Y X).le)

theorem entropy_integrable (h : Proper w C) (Y : Fin n → Point3) :
    Integrable (entropyIntegrand (law w C Y)) := by
  have he : EntropyControl (law w C Y) 2
      (∫ X, (law w C Y X)^(2:ℝ)) (∫ X, r2 X * law w C Y X) :=
    ⟨h.integrable Y, fun X => (h.pos Y X).le, ⟨h.square Y,le_rfl⟩, h.second Y,le_rfl⟩
  exact he.integrable_entropy (by norm_num)

end Proper

#print axioms Proper.integral
#print axioms Proper.entropy_integrable

end TriEntropy
end
end Landau.Sharp
