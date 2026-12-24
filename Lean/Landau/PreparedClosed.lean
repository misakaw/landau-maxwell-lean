module

public import Landau.GraphIdentification
public import Landau.FlowDecay

@[expose] public section

/-!
# Evaluation of the closed functional at a smooth positive density

No second rotation derivatives are needed here. In particular this
identity holds at every endpoint of the regularized time interval.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology Dynamics
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {d : ℕ} {u : Space d → ℝ} {μ : Measure (Space d)} {r s : ℝ}

def densityOf (u : Space d → ℝ) (x : Space d) := Real.exp (u x)
def rootGradient (u : Space d → ℝ) : VectorField d := fun x i => D i (root u) x

theorem sqrtDensity_exp (u : Space d → ℝ) : sqrtDensity (densityOf u) = root u := by
  funext x
  change Real.sqrt (Real.exp (u x)) = root u x
  rw [← root_sq,Real.sqrt_sq (show 0 ≤ root u x from (Real.exp_pos _).le)]

theorem Prepared.rootGradient_weak [IsProbabilityMeasure (law u)] (h : Prepared u) :
    WeakGradient (sqrtDensity (densityOf u)) (rootGradient u) := by
  rw [sqrtDensity_exp]
  have hd (i : Fin d) : MemLp (D i (root u)) 2 volume :=
    mem_by_root h.smooth (smooth_D i (smooth_root h.smooth)).continuous (h.score i)
      (fun x => by rw [D_root h.smooth]; ring)
  refine ⟨fun i => (hd i).locallyIntegrable (by norm_num),?_⟩
  intro i φ hφ hc
  have hφ' : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  have hdφ : MemLp (D i φ) 2 volume := (smooth_D i hφ).continuous.memLp_of_hasCompactSupport
    (hc.fderiv_apply ℝ _)
  exact ((mean_inner (hd i) hφ').value.trans
    (weak_D i (smooth_root h.smooth) hφ (mem_root h.smooth) hφ' (hd i) hdφ).symm).trans
    (congrArg Neg.neg (mean_inner (mem_root h.smooth) hdφ).value.symm)

theorem rootGradient_channel (hu : ContDiff ℝ ∞ u) (c : Channel d) (x : Space d) :
    channelField x (rootGradient u x) c = (1/2) * root u x * X c u x := by
  rcases c with i|⟨i,j⟩
  · exact D_root hu i x
  · exact rot_root hu i j x

theorem four_local (hu : ContDiff ℝ ∞ u) (w : Channel d → ℝ) (x : Space d) :
    4 * (∑ c, w c * channelField x (rootGradient u x) c ^ 2) = localEnergy w u x := by
  unfold localEnergy gamma carré
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [rootGradient_channel hu,mul_pow,mul_pow,root_sq]
  ring

theorem Prepared.closedF_exp (h : Prepared u) (hd : 2 ≤ d) (hn : Standard (law u)) :
    closedF (densityOf u) =
      ENNReal.ofReal (fisher u (diffusivity (law u)) (order d)) := by
  let _ := hn.prob
  let w := weights (diffusivity (law u)) (order d)
  have hp (c : Channel d) : 0 < w c := hn.weights_pos hd (density_ac (densityOf u)) c
  have hnn (x : Space d) : 0 ≤ localEnergy w u x := by
    rw [← four_local h.smooth]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun c _ => mul_nonneg (hp c).le (sq_nonneg _))
  have hm := h.mean_localEnergy (diffusivity (law u)) (order d)
  rw [h.rootGradient_weak.closedF_eq,← hm.value,
    ofReal_integral_eq_lintegral_ofReal hm.integrable (ae_of_all _ hnn)]
  change 4 * gradientCost (law u) (rootGradient u) = _
  unfold gradientCost
  rw [← lintegral_const_mul' _ _ (by norm_num : (4:ℝ≥0∞) ≠ ⊤)]
  refine lintegral_congr fun x => ?_
  rw [hn.cost_at x (rootGradient u x) hd,← four_local h.smooth,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num

theorem density_mix [IsProbabilityMeasure μ] (r : ℝ) (hs : 0 < s) :
    Density (mix μ r s) :=
  ⟨(mean_mix μ r hs).integrable,fun x => (mix_pos x r μ hs).le⟩

theorem densityOf_logMix [IsProbabilityMeasure μ] (r : ℝ) (hs : 0 < s) :
    densityOf (logMix μ r s) = mix μ r s := funext (exp_logMix μ r hs)

theorem Standard.measure_mix (h : Standard μ) (r : ℝ) (hs : 0 < s) :
    densityMeasure (mix μ r s) = law (logMix μ r s) := by
  let _ := h.prob
  rw [← densityOf_logMix (μ := μ) r hs]
  rfl

theorem Standard.coeff_mix (h : Standard μ) (hd : 2 ≤ d) (hrs : Rescaling r s) :
    diffusivity (densityMeasure (mix μ r s)) = smoothedCoeff (diffusivity μ) r s := by
  let _ := h.prob
  rw [h.measure_mix r hrs.2.1,← h.mixed_diffusion r hd hrs]
  rfl

theorem Standard.closedF_mix (h : Standard μ) (hd : 2 ≤ d) (hrs : Rescaling r s)
    (hp : Prepared (logMix μ r s)) :
    closedF (mix μ r s) = ENNReal.ofReal (smoothedProduction μ r s + d) := by
  let _ := h.prob
  have hv := hp.closedF_exp hd (h.mixed_standard r hrs)
  rw [densityOf_logMix r hrs.2.1,← h.measure_mix r hrs.2.1,h.coeff_mix hd hrs] at hv
  unfold smoothedProduction production
  rw [sub_add_cancel]
  exact hv

theorem Standard.mass_one (h : Standard μ) : mass μ = 1 := by
  let _ := h.prob
  simp [mass,Measure.real]

theorem Standard.closedD_mix (h : Standard μ) (hd : 2 ≤ d) (hrs : Rescaling r s)
    (hp : Prepared (logMix μ r s)) :
    closedD (mix μ r s) = ENNReal.ofReal (smoothedProduction μ r s) := by
  let _ := h.prob
  have hm : Standard (densityMeasure (mix μ r s)) := by
    rw [h.measure_mix r hrs.2.1]
    exact h.mixed_standard r hrs
  rw [closedD,h.closedF_mix hd hrs hp,hm.mass_one,one_pow,mul_one,
    ← ENNReal.ofReal_sub _ (by positivity : (0:ℝ) ≤ d),add_sub_cancel_right]

end
end Landau.Velocity
