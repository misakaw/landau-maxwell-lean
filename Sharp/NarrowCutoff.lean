module
public import Sharp.NarrowWindow
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


def cutoffTime := Real.log (16/3) / 2

theorem cutoff_pos : 0 < cutoffTime :=
  half_pos (Real.log_pos (by norm_num : (1:ℝ)<16/3))

theorem scale_cutoff : scale cutoffTime = 13/16 := by
  rw [scale,cutoffTime,show -2*(Real.log (16/3)/2) = -Real.log (16/3) by ring,
    Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<16/3)]
  norm_num

theorem scale_order {a b : ℝ} : scale a ≤ scale b ↔ a ≤ b := by
  rw [scale,scale,sub_le_sub_iff_left, Real.exp_le_exp]
  constructor <;> intro h <;> linarith

theorem narrow_cutoff {d : ℕ} {μ : Measure (Space d)} {t : ℝ}
    (hd : 2 ≤ d) (hw : NarrowWindow μ t) (ht : cutoffTime ≤ t) :
    NarrowWindow μ cutoffTime := by
  obtain ⟨⟨⟨_,hl,h₂,h₃,i,hi,hp,hu,_,hj⟩,h₂',h₃'⟩,_⟩ := hw
  have hs := scale_order.mpr ht
  have hq := order_pos hd
  have hr : 13/16 ≤ rampWidth d cutoffTime := by
    have hn : (d:ℝ)/order d=1+1/order d := by field_simp;unfold order;ring
    rw [rampWidth,scale_cutoff,hn]
    linarith only [(reciprocal_order hd).1]
  have hl' : width d ≤ 3/5 := by unfold width;split_ifs <;> norm_num
  have hr' : diffusivity μ i < rampWidth d cutoffTime := by linarith only [hu,hl',hr]
  refine ⟨⟨⟨cutoff_pos,ht.trans hl, fun h => hs.trans_lt (h₂ h), fun h => hs.trans_lt (h₃ h),
    i,hi,hp,hu,hr',hj⟩, fun h => hs.trans_lt (h₂' h), fun h => hs.trans_lt (h₃' h)⟩,
    i,hi,lt_min (lt_min hu hr') ?_⟩
  have h₁ := (reciprocal_order hd).2
  have h₂ : 17/20 ≤ 9/10-1/order d/20 := by linarith only [h₁]
  rw [movingWidth, lt_div_iff₀ (moving_denom hd cutoff_pos)]
  have h₃ : 1-(1-1/order d)*scale cutoffTime ≤ 1 := by
    rw [scale_cutoff];linarith only [h₁]
  linarith only [mul_le_mul_of_nonneg_left h₃ hp.le,
    mul_le_mul h₂ hr (by norm_num) (by linarith only [h₂]),hu,hl']

end
end Landau.Sharp
