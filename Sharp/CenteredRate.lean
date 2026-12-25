module
public import Sharp.Centered
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {u : Space d → ℝ} {r b : ℝ}

theorem centered_rate [IsProbabilityMeasure (law u)] (hd : 2 ≤ d) (h : Regular u)
    (ht : ∑ i, temp u i = (d:ℝ)) (hr : 0 ≤ r) (hr' : r < 1)
    (hb : 0 ≤ b) (hm : ∀ i, 1-r ≤ diffusion u i)
    (hM : ∀ i, diffusion u i ≤ 1-r+b) :
    phi u (diffusion u) (order d)/2 + production u (diffusion u) (order d) +
        production u (diffusion u) (order d)^2/(d:ℝ) ≤
      (3*((d:ℝ)/order d)*r + b/(2*order d))/(1-r) *
        production u (diffusion u) (order d) + b*(d:ℝ)/(2*order d) := by
  have hq := order_pos hd
  have hp := sub_pos.mpr hr'
  have h₀ := regular_rate (diffusion u) (order d) hd h rfl hp.le hb
    (h.diffusion_pos hd ht) hm hM
  have h₁ := mul_le_mul_of_nonneg_left (centered_source hd h ht hm)
    (show 0 ≤ 3*((d:ℝ)/order d) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (centered_trace hd h ht hm)
    (show 0 ≤ (3*((d:ℝ)/order d)*r + b/(2*order d))/(1-r) by positivity)
  refine h₀.trans ?_
  rw [← mul_assoc,div_mul_cancel₀ _ hp.ne'] at h₂
  rw [show order d*b*(∑ i, info u i)/(2*order d^2) =
    b/(2*order d)*(∑ i, info u i) by field_simp,show b*(d:ℝ)/(2*order d) =
    b/(2*order d)*d by ring]
  linarith only [h₁,h₂]

theorem centered_universal [IsProbabilityMeasure (law u)] (hd : 2 ≤ d) (h : Regular u)
    (ht : ∑ i, temp u i = (d:ℝ)) (hr : 0 ≤ r) (hr' : r < 1)
    (hm : ∀ i, 1-r ≤ diffusion u i) (hM : ∀ i, diffusion u i ≤ 1+r/order d) :
    phi u (diffusion u) (order d)/2 + production u (diffusion u) (order d) +
        production u (diffusion u) (order d)^2/(d:ℝ) ≤
      7*r/(1-r)*production u (diffusion u) (order d) +
        ((d:ℝ)/order d)^2*r/2 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hq := order_pos hd
  have hp := sub_pos.mpr hr'
  have hq' : order d = (d:ℝ)-1 := rfl
  have hb (i) : diffusion u i ≤ 1-r+(d:ℝ)/order d*r := by
    apply (hM i).trans
    field_simp
    rw [hq']
    exact le_of_eq (by ring)
  refine (centered_rate hd h ht hr hr' (by positivity) hm hb).trans ?_
  apply add_le_add
  · refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hp.le)
      (h.production_nonneg hd ht)
    field_simp
    have he : 0 ≤ (8*(d:ℝ)-7)*((d:ℝ)-2)*r :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hr
    rw [hq']
    linarith only [he]
  exact le_of_eq (by field_simp)

#print axioms centered_rate
#print axioms centered_universal

end
end Landau.Sharp
