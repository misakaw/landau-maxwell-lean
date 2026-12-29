module
public import Sharp.Glide29Limit
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Glide
variable {d : ℕ}

open Landau.Velocity.LocalLimit
variable {f g b a p q : Space d → ℝ} {c h t K : ℝ} {k : Fin d}

variable {F B : ℕ → Space d → ℝ}

/-- A uniform bound on the remainder of forward differences passes
to the limit without any assumption on a pointwise density lower bound. -/
theorem transfer (hf : Integrable f) (hb : Integrable b)
    (hd : ∀ x, HasDerivAt (fun s : ℝ => f (x+s • e k)) (b x) 0)
    (hF : ∀ᶠ n in atTop, Integrable (F n) ∧ Integrable (B n) ∧
      ∀ h : ℝ, 0 < h → gap (B n) (step k h (F n)) ≤ c*h)
    (hL : Tendsto (fun n => gap (F n) f) atTop (𝓝 0))
    (hh : 0 < h) : gap b (step k h f) ≤ c*h := by
  rw [gap_comm]
  apply gap_limit hf hb (step_int hf k h) hd
  intro s hs
  have ht : Tendsto (fun n => 2*gap (F n) f/h+c*h+c*s+2*gap (F n) f/s)
      atTop (𝓝 (c*h+c*s)) := by
    simpa using ((((hL.const_mul 2).div_const h).add_const (c*h)).add_const (c*s)).add
      ((hL.const_mul 2).div_const s)
  apply ge_of_tendsto ht
  filter_upwards [hF] with n hn
  obtain ⟨hi,hj,he⟩ := hn
  have h₁ := gap_triangle (step_int hf k h) (step_int hi k h) (step_int hf k s)
  have h₂ := gap_triangle (step_int hi k h) hj (step_int hf k s)
  have h₃ := gap_triangle hj (step_int hi k s) (step_int hf k s)
  rw [gap_comm (step k h f) (step k h (F n))] at h₁
  rw [gap_comm (step k h (F n)) (B n)] at h₂
  linarith only [h₁,h₂,h₃,he h hh,he s hs,step_stability hi hf k hh,step_stability hi hf k hs]

theorem strong_derivative (hf : Integrable f) (hb : Integrable b)
    (hd : ∀ x, HasDerivAt (fun s : ℝ => f (x+s • e k)) (b x) 0)
    (hF : ∀ᶠ n in atTop, Integrable (F n) ∧ Integrable (B n) ∧
      ∀ h : ℝ, 0 < h → gap (B n) (step k h (F n)) ≤ c*h)
    (hL : Tendsto (fun n => gap (F n) f) atTop (𝓝 0)) :
    Tendsto (fun n => gap (B n) b) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨h,hh,hx⟩ := (eventually_mem_nhdsWithin.and
    ((h₀.const_mul (2*c)).eventually (gt_mem_nhds (show 2*c*0 < ε by simpa using hε)))).exists
  have hr := transfer hf hb hd hF hL (show 0 < h from hh)
  rw [gap_comm] at hr
  have ht : Tendsto (fun n => 2*c*h+2*gap (F n) f/h) atTop (𝓝 (2*c*h)) := by
    simpa using ((hL.const_mul 2).div_const h).const_add (2*c*h)
  filter_upwards [hF,ht.eventually (gt_mem_nhds hx)] with n hn hl
  obtain ⟨hi,hj,he⟩ := hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (gap_nonneg _ _)]
  exact lt_of_le_of_lt (by
    linarith only [gap_triangle hj (step_int hi k h) hb,
      gap_triangle (step_int hi k h) (step_int hf k h) hb,hr,he h hh,
      step_stability hi hf k (show 0 < h from hh)]) hl

#print axioms strong_derivative

end Glide
end
end Landau.Sharp
