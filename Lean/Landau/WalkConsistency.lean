module

public import Landau.WalkAction

@[expose] public section

/-! The normalized one-step error tends to zero uniformly in the whole
velocity space and on bounded time intervals. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000


namespace System
variable {d : ℕ} {φ : Space d → ℝ} {C T ε : ℝ} {S : System d}

theorem Growth.channel_modulus (h : S.Growth C T) (a : Channel d)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (he : 0 < ε) :
    ∃ η > 0, ∀ z ∈ Ioo 0 η, ∀ t ∈ Icc 0 T, ∀ x,
      |localAction φ x (S.drift x) (S.noise a t x) z -
        localAction φ x (S.drift x) (S.noise a t x) 0| ≤ ε := by
  obtain ⟨R,hR⟩ := hc.isCompact.isBounded.exists_norm_le
  let A : ℝ := 1 + Real.sqrt C * Real.sqrt (1+d)
  have ha : 0 < A := by unfold A; positivity
  let F (p : ℝ × Phase d) :=
    localAction φ p.2.2 (S.drift p.2.2) (S.noise a p.2.1 p.2.2) p.1
  have hf : Continuous F := action_cont hφ continuous_snd.snd
    (S.drift_smooth.continuous.comp continuous_snd.snd)
    ((S.joint a).comp continuous_snd) continuous_fst
  obtain ⟨δ,hδ,hh⟩ := compact_modulus (isCompact_Icc (a := (0:ℝ)) (b := 1))
    ((isCompact_Icc (a := 0) (b := T)).prod
      (isCompact_closedBall (0 : Space d) (2*R+1))) hf he
  refine ⟨min δ (min 1 (1/(4*A))),by positivity,fun z hz t ht x => ?_⟩
  obtain ⟨hd,hz',ha'⟩ := (show z < δ ∧ z < 1 ∧ z < 1/(4*A) from by
    simpa only [lt_min_iff] using hz.2)
  have hi : z ∈ Icc (0:ℝ) 1 := ⟨hz.1.le,hz'.le⟩
  have hj : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  rcases le_or_gt ‖x‖ (2*R+1) with hx|hx
  · exact hh z hi 0 hj (by rwa [Real.dist_eq,sub_zero,abs_of_pos hz.1]) (t,x)
      ⟨ht,by rwa [Metric.mem_closedBall,dist_zero_right]⟩
  · have hb := coeff_linear h.nonneg (h.drift_bound x)
    have hn := coeff_linear h.nonneg (h.noise_bound a t ht x)
    rw [action_far hR ha hb hn hi ha'.le hx,
      action_far hR ha hb hn hj (by positivity) hx,sub_self,abs_zero]
    exact he.le

theorem Growth.channel_consistency (h : S.Growth C T) (a : Channel d)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (he : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ t ∈ Icc 0 T, ∀ x,
      |(φ (S.jump δ t (a,true) x)+φ (S.jump δ t (a,false) x))/2 - φ x -
        δ * localAction φ x (S.drift x) (S.noise a t x) 0| ≤ δ*ε := by
  obtain ⟨η,hη,hh⟩ := h.channel_modulus a hφ hc he
  filter_upwards [Ioo_mem_nhdsGT (pow_pos hη 2)] with δ hδ
  intro t ht x
  obtain ⟨z,hz,heq⟩ := move_taylor x (S.drift x) (S.noise a t x) hφ hδ.1
  have hz' := hz.2.trans ((Real.sqrt_lt hδ.1.le hη.le).mpr hδ.2)
  simp only [jump,heq,← mul_sub,abs_mul,abs_of_pos hδ.1]
  exact mul_le_mul_of_nonneg_left (hh z ⟨hz.1,hz'⟩ t ht x) hδ.1.le

theorem Growth.consistency [NeZero d] (h : S.Growth C T) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (he : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ t ∈ Icc 0 T, ∀ x,
      |S.average δ t φ x - φ x - δ * S.op t φ x| ≤ δ*ε := by
  have ha := eventually_all.mpr fun a => h.channel_consistency a hφ hc he
  filter_upwards [ha] with δ hδ
  intro t ht x
  let A (a : Channel d) :=
    (φ (S.jump δ t (a,true) x)+φ (S.jump δ t (a,false) x))/2
  let B (a : Channel d) := localAction φ x (S.drift x) (S.noise a t x) 0
  have hh := (uniform_abs (fun a => A a - φ x - δ*B a)).trans
    (uniform_le (fun a => hδ a t ht x))
  have heq : uniform (fun a => A a - φ x - δ*B a) = uniform A - φ x - δ*uniform B := by
    rw [← uniform_offset A,← uniform_mul]
    simp only [uniform,Finset.sum_sub_distrib,mul_sub]
  rw [heq] at hh
  rw [average,uniform_pair]
  exact hh

end System
end
end Landau.Velocity.Walk
