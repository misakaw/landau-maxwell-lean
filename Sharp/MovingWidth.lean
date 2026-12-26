module
public import Sharp.MovingLoad
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Landau.Dynamics Landau.Velocity.Walk

variable {d : ℕ} {ν : Curve d} {t : ℝ}

def movingWidth (d : ℕ) (t : ℝ) :=
  (9/10 - (1/order d)/20) * rampWidth d t / (1 - (1-1/order d)*scale t)

theorem reciprocal_order (hd : 2 ≤ d) : 1/order d ∈ Icc (0:ℝ) 1 := by
  have hq := order_pos hd
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  exact ⟨by positivity, (div_le_iff₀ hq).mpr (by unfold order; linarith)⟩

theorem moving_denom (hd : 2 ≤ d) (ht : 0 < t) :
    0 < 1 - (1-1/order d)*scale t := by
  have hq := order_pos hd
  linarith only [(scale_range ht).2, mul_nonneg (reciprocal_order hd).1 (scale_range ht).1.le]

theorem moving_positive (hd : 2 ≤ d) (ht : 0 < t) : 0 < movingWidth d t := by
  have hq := order_pos hd
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < 9/10 - (1/order d)/20 := by linarith only [(reciprocal_order hd).2]
  have hs := (scale_range ht).1
  unfold movingWidth rampWidth
  exact div_pos (mul_pos hp (mul_pos (div_pos (by linarith) hq) hs)) (moving_denom hd ht)

theorem moving_early (hv : MomentFlow ν) (ht : 0 < t)
    (h : ∀ i, movingWidth d t ≤ diffusivity (ν 0) i) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  let δ := movingWidth d t
  let m := 1/order d
  let c := 9/10 - m/20 + δ*(1-m)/(1+m)
  let k := c*(1+m)/δ
  have hd := hv.dim
  have hq := order_pos hd
  have hm : m ∈ Icc (0:ℝ) 1 := reciprocal_order hd
  have hδ : 0 < δ := moving_positive hd ht
  have hl := min_of_lower hv hδ.le h
  have hm₀ := hm.1
  have hn : (d:ℝ)/order d = 1+m := by unfold m; field_simp; unfold order; ring
  have hmd : m/(1+m) = 1/(d:ℝ) := by rw [← hn]; unfold m; field_simp
  have hc : 0 < c := add_pos_of_pos_of_nonneg (by linarith only [hm.2])
    (div_nonneg (mul_nonneg hδ.le (sub_nonneg.mpr hm.2)) (by positivity))
  have hk : 0 < k := by unfold k; positivity
  have hs : δ * (1 - (1-m)*scale t) = (9/10 - m/20)*((1+m)*scale t) := by
    unfold δ movingWidth rampWidth
    rw [hn, div_mul_cancel₀ _ (moving_denom hd ht).ne']
  have hc' : c*(1+m) = (9/10 - m/20)*(1+m) + δ*(1-m) := by
    unfold c
    rw [add_mul, div_mul_cancel₀ _ (by positivity)]
  have hk' : k*scale t ≤ 1 := by
    unfold k
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ, hc']
    linarith only [hs]
  refine start_cap hv ht hm hmd hk hk' ?_
  intro r hr hx n hreg
  have he : c*(1+m)*scale r = δ*(k*scale r) := by unfold k; field_simp
  exact moving_load hv hr n hreg hl hδ rfl hm hx rfl he

theorem moving_plane (t : ℝ) :
    movingWidth 2 t = 17/10 * scale t := by norm_num [movingWidth,rampWidth,order]; ring

theorem moving_space (t : ℝ) :
    movingWidth 3 t = (21/16 * scale t) / (1-scale t/2) := by
  norm_num [movingWidth,rampWidth,order]
  ring

end
end Landau.Sharp
