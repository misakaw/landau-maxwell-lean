module

public import Landau.BlendFisher

@[expose] public section

/-! Escape of the hot component. All limits are along the real half-line ε → 0⁺. -/

namespace Landau.Velocity.Radial
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {d : ℕ} {φ : Space d → ℝ} {a b t s ε η : ℝ}

def cold (η ε : ℝ) := (1-η)/(1-ε)
def hot (η ε : ℝ) := η/ε
def profile (η ε t : ℝ) : Space d → ℝ := path ε (cold η ε) (hot η ε) t
def remaining (η t : ℝ) := 1 - factor t * η

structure Fraction (η : ℝ) : Prop where
  pos : 0 < η
  small : η < 1

theorem base_limit : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

theorem one_limit : Tendsto (fun ε : ℝ => 1-ε) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub base_limit

theorem cold_limit (η t : ℝ) : Tendsto (fun ε => variance (cold η ε) t)
    (𝓝[>] 0) (𝓝 (remaining η t)) := by
  have hc : Tendsto (cold η) (𝓝[>] 0) (𝓝 (1-η)) := by
    simpa only [div_one] using! (tendsto_const_nhds (x := 1-η)).div one_limit one_ne_zero
  have hh : Continuous (fun a => variance a t) := by unfold variance; fun_prop
  have he : variance (1-η) t = remaining η t := by unfold variance remaining; ring
  rw [← he]
  exact (hh.tendsto _).comp hc

theorem gauss_param (x : Space d) (ha : 0 < a) : ContinuousAt (fun s => gauss s x) a := by
  unfold gauss
  fun_prop (disch := positivity)

theorem gauss_uniform (x : Space d) (hb : 1 ≤ b) :
    gauss b x ≤ (Real.sqrt (Real.pi * 2))⁻¹ ^ d := by
  have hp : 0 < b := zero_lt_one.trans_le hb
  apply (gauss_bound x hp).trans
  apply pow_le_pow_left₀ (by positivity)
  rw [← one_div,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  apply Real.sqrt_le_sqrt
  exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le

namespace Fraction

variable (h : Fraction η)
include h

theorem blend (he : ε ∈ Ioo 0 η) : Blend ε (cold η ε) (hot η ε) := by
  have he' := sub_pos.mpr (he.2.trans h.small)
  have he₀ := he.1
  refine ⟨he₀,he.2.trans h.small,div_pos (sub_pos.mpr h.small) he',
    div_pos h.pos he₀,?_⟩
  unfold cold hot
  field_simp
  ring

omit h in
theorem large (he : ε ∈ Ioo 0 η) (t : ℝ) : 1 ≤ variance (hot η ε) t := by
  have hh : 1 < hot η ε := (one_lt_div he.1).mpr he.2
  exact le_add_of_nonneg_right (mul_nonneg (factor_pos t).le (sub_nonneg.mpr hh.le))

theorem remains (ht : 0 ≤ t) : 0 < remaining η t := by
  have hh := mul_le_mul_of_nonneg_right (factor_le ht) h.pos.le
  unfold remaining
  linarith [h.small]

theorem hot_small (t : ℝ) : Tendsto (fun ε => ε / variance (hot η ε) t)
    (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds base_limit ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT h.pos] with ε he
    exact div_nonneg he.1.le (zero_le_one.trans (large he _))
  · filter_upwards [Ioo_mem_nhdsGT h.pos] with ε he
    exact div_le_self he.1.le (large he _)

theorem hot_vanishes (t : ℝ) (x : Space d) :
    Tendsto (fun ε => ε * gauss (variance (hot η ε) t) x) (𝓝[>] 0) (𝓝 0) := by
  let C := (Real.sqrt (Real.pi * 2))⁻¹ ^ d
  have hi : Tendsto (fun ε => ε*C) (𝓝[>] 0) (𝓝 0) := by
    simpa using base_limit.mul_const C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT h.pos] with ε he
    exact mul_nonneg he.1.le (gauss_pos x (zero_lt_one.trans_le (large he t))).le
  · filter_upwards [Ioo_mem_nhdsGT h.pos] with ε he
    exact mul_le_mul_of_nonneg_left (gauss_uniform x (large he t)) he.1.le

theorem hot_derivative (t : ℝ) (x : Space d) (i : Fin d) :
    Tendsto (fun ε => ε * gauss (variance (hot η ε) t) x * (-(x i)/variance (hot η ε) t))
      (𝓝[>] 0) (𝓝 0) := by
  have hc := h.hot_vanishes t x
  have hs : Tendsto (fun ε => ε * gauss (variance (hot η ε) t) x / variance (hot η ε) t)
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT h.pos] with ε he
      have hp := zero_lt_one.trans_le (large he t)
      exact div_nonneg (mul_nonneg he.1.le (gauss_pos _ hp).le) hp.le
    · filter_upwards [Ioo_mem_nhdsGT h.pos] with ε he
      exact div_le_self (mul_nonneg he.1.le (gauss_pos _
        (zero_lt_one.trans_le (large he t))).le) (large he t)
  have hh := hs.mul_const (-(x i))
  rw [zero_mul] at hh
  exact hh.congr' (.of_forall fun ε => by dsimp only; ring)

theorem left_limit (ht : 0 ≤ t) (x : Space d) :
    Tendsto (fun ε => (1-ε) * gauss (variance (cold η ε) t) x)
      (𝓝[>] 0) (𝓝 (gauss (remaining η t) x)) := by
  have hh := one_limit.mul ((gauss_param x (h.remains ht)).tendsto.comp (cold_limit η t))
  simpa only [one_mul] using! hh

theorem value_limit (ht : 0 ≤ t) (x : Space d) :
    Tendsto (fun ε => profile η ε t x) (𝓝[>] 0) (𝓝 (gauss (remaining η t) x)) := by
  simpa only [add_zero] using! (h.left_limit ht x).add (h.hot_vanishes t x)

theorem gradient_limit (ht : 0 ≤ t) (x : Space d) (i : Fin d) :
    Tendsto (fun ε => D i (profile η ε t) x) (𝓝[>] 0) (𝓝 (D i (gauss (remaining η t)) x)) := by
  have hd := ((h.left_limit ht x).mul ((tendsto_const_nhds (x := -(x i))).div
    (cold_limit η t) (h.remains ht).ne')).add (h.hot_derivative t x i)
  rw [add_zero,mul_comm] at hd
  simp only [profile,path,D_two,D_gauss]
  exact hd

theorem integrand_limit (ht : 0 ≤ t) (x : Space d) (i : Fin d) :
    Tendsto (fun ε => integrand i (profile η ε t) x) (𝓝[>] 0)
      (𝓝 (integrand i (gauss (remaining η t)) x)) :=
  ((h.gradient_limit ht x i).pow 2).div (h.value_limit ht x)
    (gauss_pos x (h.remains ht)).ne'

end Fraction
end
end Landau.Velocity.Radial
