module

public import Landau.ClosedLimit

@[expose] public section

/-!
# Upper bound for smoothing and continuity of the closed energy

The coordinate channels lose a factor r⁻². Rotations commute with
isotropic convolution. There are only finitely many channels.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology Dynamics
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {d : ℕ} {ρ : Space d → ℝ} {G : VectorField d} {r s : ℝ}

def componentEnergy (G : VectorField d) (c : Channel d) : ℝ :=
  4 * (∫ x, fieldComponent G c x ^ 2)

def channelFactor (r : ℝ) : Channel d → ℝ
  | .inl _ => r^2
  | .inr _ => 1

def recoveryBound (ρ : Space d → ℝ) (G : VectorField d) (r s : ℝ) : ℝ :=
  ∑ c, weights (smoothedCoeff (diffusivity (densityMeasure ρ)) r s) (order d) c *
    (componentEnergy G c / channelFactor r c)

def ChannelBounds (ρ : Space d → ℝ) (G : VectorField d) (r s : ℝ) : Prop :=
  ∀ c : Channel d, energy (logMix (densityMeasure ρ) r s)
    (X c (logMix (densityMeasure ρ) r s)) ≤ componentEnergy G c / channelFactor r c

theorem channelBounds_of_parts
    (hi : ∀ i, info (logMix (densityMeasure ρ) r s) i ≤ 4 * (∫ x, G x i ^ 2) / r^2)
    (hj : ∀ i j, energy (logMix (densityMeasure ρ) r s)
      (rot i j (logMix (densityMeasure ρ) r s)) ≤ 4 * (∫ x, fieldComponent G (.inr (i,j)) x ^ 2)) :
    ChannelBounds ρ G r s := by
  intro c
  rcases c with i|⟨i,j⟩
  · exact hi i
  · rw [channelFactor,div_one]
    exact hj i j

theorem fisher_by_channels (u : Space d → ℝ) (M : Fin d → ℝ) (q : ℝ) :
    fisher u M q = ∑ c, weights M q c * energy u (X c u) := by
  rw [sum_weights,add_comm]
  change Rotation.vMean u / q + _ = 1/q * Rotation.vMean u + _
  rw [one_div,div_eq_inv_mul]
  rfl

theorem Standard.recovery_upper (h : Standard (densityMeasure ρ)) (hd : 2 ≤ d)
    (hrs : Rescaling r s) (hp : Prepared (logMix (densityMeasure ρ) r s))
    (hc : ChannelBounds ρ G r s) :
    closedF (mix (densityMeasure ρ) r s) ≤ ENNReal.ofReal (recoveryBound ρ G r s) := by
  rw [h.closedF_mix hd hrs hp,smoothedProduction,production,sub_add_cancel,fisher_by_channels]
  apply ENNReal.ofReal_le_ofReal
  refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hc c) ?_
  rw [← h.coeff_mix hd hrs]
  have hm : Standard (densityMeasure (mix (densityMeasure ρ) r s)) := by
    rw [h.measure_mix r hrs.2.1]
    exact h.mixed_standard r hrs
  exact (hm.weights_pos hd (density_ac _) c).le

theorem Standard.weighted_sum (h : Standard (densityMeasure ρ)) (hd : 2 ≤ d)
    (hg : WeakGradient (sqrtDensity ρ) G) (hm : ∀ c, MemLp (fieldComponent G c) 2 volume) :
    closedF ρ = ENNReal.ofReal
      (∑ c, weights (diffusivity (densityMeasure ρ)) (order d) c * componentEnergy G c) := by
  have hp := h.weights_pos hd (density_ac ρ)
  have hn (c : Channel d) : 0 ≤ componentEnergy G c :=
    mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  rw [hg.closedF_eq,h.cost_sum hd hg,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg
    (fun c _ => mul_nonneg (hp c).le (hn c))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [squareCost_norm (hm c),toLp_norm_sq,componentEnergy,
    ENNReal.ofReal_mul (hp c).le,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num
  ring

theorem Standard.recovery_tendsto (h : Standard (densityMeasure ρ)) (hd : 2 ≤ d)
    (hg : WeakGradient (sqrtDensity ρ) G) (hm : ∀ c, MemLp (fieldComponent G c) 2 volume) :
    Tendsto (fun n => ENNReal.ofReal (recoveryBound ρ G (regR n) (regS n))) atTop (𝓝 (closedF ρ)) := by
  rw [h.weighted_sum hd hg hm]
  apply ENNReal.tendsto_ofReal
  unfold recoveryBound
  refine tendsto_finsetSum _ (fun c _ => ?_)
  have hw : Tendsto (fun n => weights
      (smoothedCoeff (diffusivity (densityMeasure ρ)) (regR n) (regS n)) (order d) c)
      atTop (𝓝 (weights (diffusivity (densityMeasure ρ)) (order d) c)) := by
    rcases c with i|⟨i,j⟩
    · simp_rw [← fun n => h.coeff_mix hd (rescaling_reg n)]
      exact h.reg_diffusivity hd i
    · exact tendsto_const_nhds
  have hc : Tendsto (fun n => channelFactor (regR n) c) atTop (𝓝 1) := by
    rcases c with i|⟨i,j⟩
    · simpa only [one_pow] using! (tendsto_regR.pow 2)
    · exact tendsto_const_nhds
  simpa only [div_one,Pi.div_apply] using
    hw.mul ((tendsto_const_nhds (x := componentEnergy G c)).div hc one_ne_zero)

theorem closedF_reg_tendsto (h : Density ρ) (hd : 2 ≤ d) (hs : Standard (densityMeasure ρ))
    (hr : RootLimit h hs)
    (hp : ∀ n, Prepared (logMix (densityMeasure ρ) (regR n) (regS n)))
    (hb : ∀ G, WeakGradient (sqrtDensity ρ) G → (∀ c, MemLp (fieldComponent G c) 2 volume) →
      ∀ n, ChannelBounds ρ G (regR n) (regS n)) :
    Tendsto (fun n => closedF (regDensity ρ n)) atTop (𝓝 (closedF ρ)) := by
  refine tendsto_of_le_liminf_of_limsup_le (reg_lsc hd h hs hr) ?_
  by_cases hf : closedF ρ = ⊤
  · rw [hf]
    exact le_top
  obtain ⟨G,hg,hi⟩ := exists_finite_gradient hf
  have hm := hs.component_mem hd (density_ac ρ) hg hi
  have ht := hs.recovery_tendsto hd hg hm
  exact (limsup_le_limsup (Eventually.of_forall fun n =>
    hs.recovery_upper hd (rescaling_reg n) (hp n) (hb G hg hm n))).trans_eq ht.limsup_eq

end
end Landau.Velocity
