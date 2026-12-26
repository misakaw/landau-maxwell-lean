module
public import Sharp.PathMeasurable
public import Sharp.JointCompDensity
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Landau.Velocity.Walk Landau.Dynamics

variable {q : ℕ} {L K : ℝ} {p : ℝ → ℝ → ℝ → ℝ}

def marginalEnergy (w : Space q) := gauss 2 w * Real.log (gauss 2 w)
def fiberDensity (p : ℝ → ℝ → ℝ → ℝ) (z w : Space q) :=
  p (r2 (w+(2:ℝ) • z)) (r2 w)
def jointDensity (p : ℝ → ℝ → ℝ → ℝ) (z : Space q) (v : Space q × ℝ) :=
  gauss 2 v.1 * fiberDensity p z v.1 v.2

theorem fiberDensity_meas (hp : BridgeDensities p L K) (z : Space q) :
    Measurable (fun v : Space q × ℝ => fiberDensity p z v.1 v.2) :=
  hp.joint.comp (show Measurable (fun v : Space q × ℝ =>
    ((r2 (v.1+(2:ℝ) • z), r2 v.1), v.2)) by unfold r2; fun_prop)

theorem jointDensity_meas (hp : BridgeDensities p L K) (z : Space q) :
    Measurable (jointDensity p z) :=
  ((smooth_gauss (d := q) 2).continuous.measurable.comp measurable_fst).mul
    (fiberDensity_meas hp z)

theorem jointDensity_pos (hp : BridgeDensities p L K) (z : Space q) (v : Space q × ℝ) :
    0 < jointDensity p z v :=
  mul_pos (gauss_pos _ (by norm_num))
    (hp.bound _ _ (r2_nonneg _) (r2_nonneg _) _).1

def height (q : ℕ) : ℝ := (Real.sqrt (Real.pi * (2*2)))⁻¹ ^ q

theorem jointDensity_bound (hp : BridgeDensities p L K) (z : Space q) (v : Space q × ℝ) :
    jointDensity p z v ≤ height q * L := by
  have hg : gauss 2 v.1 ≤ height q := by
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (r2_nonneg _)) (by norm_num)))
  exact mul_le_mul hg (hp.bound _ _ (r2_nonneg _) (r2_nonneg _) _).2
    (hp.bound _ _ (r2_nonneg _) (r2_nonneg _) _).1.le (by unfold height; positivity)

theorem marginal_finite (d : ℕ) :
    Integrable (marginalEnergy (q := d)) volume := by
  have hgauss : Integrable (gauss (d := d) 2) := integrable_gauss d (by norm_num)
  have hpair (i : Fin d) : Integrable (fun w : Space d => w i ^ 2 * gauss 2 w) := by
    have h := (mean_gauss_pair i i (by norm_num : (0:ℝ)<2)).integrable
    exact h.congr (ae_of_all _ fun w => by simp [pow_two])
  have hbase : Integrable (fun w : Space d => r2 w * gauss 2 w) := by
    have hs : Integrable (fun w : Space d => ∑ i, (w i)^2 * gauss 2 w) :=
      integrable_finsetSum _ (fun i _ => hpair i)
    exact hs.congr (ae_of_all _ fun w => by simp [r2, Finset.sum_mul])
  apply ((hgauss.const_mul (Real.log (height d))).sub (hbase.div_const 4)).congr
  filter_upwards with w
  have he : gauss 2 w = height d * Real.exp (-(r2 w)/(2*2)) := rfl
  have hh : 0 < height d := by unfold height; positivity
  simp only [marginalEnergy, Pi.sub_apply, he, Real.log_mul hh.ne' (Real.exp_pos _).ne',
    Real.log_exp]
  ring

end
end Landau.Sharp
