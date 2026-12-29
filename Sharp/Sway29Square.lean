module
public import Sharp.Sway29Noise
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Sway
open Flex AngleMix
variable {d : ℕ}
variable {n : ℕ} {w : Fin n → ℝ}

variable {C P : Fin n → (Mat d)} {c L : ℝ}

theorem Proper.within (h : Proper w C) (Y V : Fin n → Space d)
    (hp : ∀ i, (P i).IsSymm) (j : Fin d) (H : Fin n → ℝ) {b : ℝ}
    (hb : Mean volume b
      (numerator w (kernel C Y) (fun i X => (loss w C Y j H i X)^2)))
    (a : ℝ) :
    0 ≤ cost w C V P + 2*a*feedback w C Y (aim j H) V P + a^2*b := by
  have hd := ((h.cost_mean Y V hp).add ((h.back_mean Y (aim j H) V hp).scale (2*a))).add
    (hb.scale (a^2))
  rw [← hd.value]
  apply integral_nonneg
  intro X
  dsimp only [Pi.zero_apply]
  rw [loss_product]
  simp only [numerator,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i _
  have hp₀ : 0 ≤ kernel C Y i X := (normal_pos (h.spd i) (Y i) X).le
  linarith only [mul_nonneg (mul_nonneg (h.wt i) hp₀)
    (sq_nonneg (tang C Y V P i X + a*loss w C Y j H i X))]

theorem scalar {cost feedback b B : ℝ} (hB : 0 < B) (hb : b ≤ B)
    (h : ∀ a : ℝ, 0 ≤ cost+2*a*feedback+a^2*b) :
    feedback^2 ≤ cost*B := by
  have hp := h (-feedback/B)
  have hq := mul_le_mul_of_nonneg_left hb (sq_nonneg (-feedback/B))
  have hs : 0 ≤ cost+2*(-feedback/B)*feedback+(-feedback/B)^2*B := by
    linarith only [hp,hq]
  field_simp at hs
  linarith only [hs]

/-- A dimension-free bound on the law and score part of the
derivative for an axial test, including tests of zero variance. -/
theorem Proper.axial (h : Proper w C) (Y V : Fin n → Space d) (hp : ∀ i, (P i).IsSymm)
    (j : Fin d) (H : Fin n → ℝ) (hv : ∀ i, (C i)⁻¹ j j ≤ c)
    (hc : 0 < c) (hl : 0 ≤ L) (h₂ : ∑ i, w i*(H i)^2 ≤ L)
    (h₄ : ∑ i, w i*(H i)^4 ≤ 3*L^2) :
    (feedback w C Y (aim j H) V P)^2 ≤ cost w C V P*(2*c*L) := by
  have hbound (x : ℝ) (hx : L < x) :
      (feedback w C Y (aim j H) V P)^2 ≤ cost w C V P*(2*c*x) := by
    have hx' := lt_of_le_of_lt hl hx
    obtain ⟨b,hb,hb'⟩ := h.loss_cost Y j H hv hc hx' (h₂.trans hx.le)
      (h₄.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hx.le 2) (by norm_num)))
    exact scalar (by positivity) hb (h.within Y V hp j H hb')
  have hlim : Tendsto (fun x => cost w C V P*(2*c*x)) (𝓝[>] L)
      (𝓝 (cost w C V P*(2*c*L))) :=
    (continuous_const.mul (continuous_const.mul continuous_id)).continuousWithinAt
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono (fun x hx => hbound x hx))

#print axioms Proper.axial

end Sway
end
end Landau.Sharp
