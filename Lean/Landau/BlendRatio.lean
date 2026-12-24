module

public import Landau.BlendLimit

@[expose] public section

/-! The two successive ratio limits in (23), with no restriction on the interval length. -/

namespace Landau.Velocity.Radial
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {d : ℕ} {φ : Space d → ℝ} {a b t s ε η : ℝ}

def ratio (η s t : ℝ) : ℝ := factor (t-s) * (remaining η s / remaining η t)

theorem factor_sub (s t : ℝ) : factor (t-s) = factor t / factor s := by
  unfold factor
  rw [mul_sub,Real.exp_sub]

theorem ratio_limit (s t : ℝ) :
    Tendsto (fun η => ratio η s t) (𝓝[>] 0) (𝓝 (factor (t-s))) := by
  have he (u : ℝ) : Tendsto (fun η => remaining η u) (𝓝[>] 0) (𝓝 1) := by
    simpa only [mul_zero,sub_zero] using!
      (tendsto_const_nhds (x := (1:ℝ))).sub (base_limit.const_mul (factor u))
  simpa only [div_one,mul_one] using!
    ((he s).div (he t) one_ne_zero).const_mul (factor (t-s))

namespace Fraction
variable (h : Fraction η)
include h

theorem limit_form (d : ℕ) (ht : 0 ≤ t) :
    limitD d η t = d * factor t * η / remaining η t := by
  have hh := h.remains ht
  rw [limitD,sub_eq_iff_eq_add]
  field_simp
  unfold remaining
  ring

theorem limit_pos (hd : 2 ≤ d) (ht : 0 ≤ t) : 0 < limitD d η t := by
  rw [h.limit_form d ht]
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  exact div_pos (mul_pos (mul_pos hd' (factor_pos t)) h.pos) (h.remains ht)

theorem ratio_eq (hd : 2 ≤ d) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    limitD d η t / limitD d η s = ratio η s t := by
  rw [h.limit_form d ht,h.limit_form d hs,ratio,factor_sub]
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hη := h.pos
  have ha := h.remains hs
  have hb := h.remains ht
  have hl := factor_pos s
  field_simp

theorem production_ratio (hd : 2 ≤ d) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Tendsto (fun ε => (closedD (profile (d := d) η ε t)).toReal /
      (closedD (profile (d := d) η ε s)).toReal) (𝓝[>] 0) (𝓝 (ratio η s t)) := by
  rw [← h.ratio_eq hd hs ht]
  exact (h.production_limit hd ht).div (h.production_limit hd hs) (h.limit_pos hd hs).ne'

end Fraction

theorem approach (hd : 2 ≤ d) (hs : 0 ≤ s) (ht : 0 ≤ t)
    {c : ℝ} (hc : c < factor (t-s)) :
    ∃ ε a b, Blend ε a b ∧ 0 < (closedD (path (d := d) ε a b s)).toReal ∧
      c * (closedD (path (d := d) ε a b s)).toReal <
        (closedD (path (d := d) ε a b t)).toReal := by
  have hx : ∀ᶠ η in 𝓝[>] (0:ℝ), Fraction η ∧ c < ratio η s t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,(ratio_limit s t).eventually_const_lt hc]
      with η hη hgt
    exact ⟨⟨hη.1,hη.2⟩,hgt⟩
  obtain ⟨η,h,hc'⟩ := hx.exists
  have hy := (h.production_ratio hd hs ht).eventually_const_lt hc'
  have hz := (h.production_limit hd hs).eventually_const_lt (h.limit_pos hd hs)
  obtain ⟨ε,hε,hpos,hr⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 η from
    Ioo_mem_nhdsGT h.pos).and (hz.and hy)).exists
  exact ⟨ε,_,_,h.blend hε,hpos,(lt_div_iff₀ hpos).mp hr⟩

end
end Landau.Velocity.Radial
