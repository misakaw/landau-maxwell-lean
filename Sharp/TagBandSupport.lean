module
public import Sharp.ChordCold
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


variable {δ : ℝ}

theorem tag_width_bound (hd : 2 ≤ d) (hδ : δ ≤ 1) (ht : 0 < t) :
    |Real.sqrt (bandClock d δ t)| ≤ 1 := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_iff]
  refine ⟨zero_le_one,?_⟩
  rw [one_pow,Chord.band_expansion]
  refine le_trans ?_ (scale_range ht).2.le
  have h := mul_le_of_le_one_left (Chord.drift_pos hd ht).le hδ
  unfold Chord.driftWidth at h ⊢
  linarith only [h]

theorem tag_residual_bound (hd : 2 ≤ d) (hs : Standard μ)
    (hδ : MinDiffusion μ δ) (ht : 0 ≤ t) (i : Fin d) :
    |tagResidual μ δ t i| ≤ 2 := by
  rw [abs_of_nonneg (tagResidual_nonneg μ hs hδ.2.2 i t)]
  exact tagResidual_le_two μ hs hd hδ.1 i t ht

def tag_heat_speed (d : ℕ) (δ t : ℝ) :=
  deriv (bandClock d δ) t / (2*Real.sqrt (bandClock d δ t))

theorem tag_heat_speed_cont (hd : 2 ≤ d) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (ht : 0 < t) : ContinuousAt (tag_heat_speed d δ) t := by
  have h := (bandClock_contDiff d δ).continuous_deriv (by simp)
  exact h.continuousAt.div (continuousAt_const.mul
    (bandClock_contDiff d δ).continuous.continuousAt.sqrt)
    (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (bandClock_pos_of_pos hd hδ hδ' ht)).ne')

theorem tag_speed_loc_bounded (hd : 2 ≤ d) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (ht : 0 < t) :
    ∃ A, 0 ≤ A ∧ ∀ᶠ s in 𝓝 t, 0 < s ∧ |tag_heat_speed d δ s| ≤ A := by
  have hh := (tag_heat_speed_cont hd hδ hδ' ht).abs
  refine ⟨|tag_heat_speed d δ t|+1,by positivity,?_⟩
  have he := hh.eventually (gt_mem_nhds (lt_add_one |tag_heat_speed d δ t|))
  filter_upwards [he,lt_mem_nhds ht] with s hs hs'
  exact ⟨hs',hs.le⟩

#print axioms tag_width_bound
#print axioms tag_speed_loc_bounded

end
end Landau.Sharp
