module
public import Sharp.Glide29Difference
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

theorem gap_limit (hf : Integrable f) (hb : Integrable b) (ha : Integrable a)
    (hd : ∀ x, HasDerivAt (fun s : ℝ => f (x+s • e k)) (b x) 0)
    (hs : ∀ s : ℝ, 0 < s → gap a (step k s f) ≤ K+c*s) :
    gap a b ≤ K := by
  let u := fun x => |a x-b x|
  let v := fun s x => |a x-step k s f x|
  let m := fun s x => min (u x) (v s x)
  have hu : Integrable u := (ha.sub' hb).abs
  have hv (s) : Integrable (v s) := (ha.sub' (step_int hf k s)).abs
  have hm (s) : Integrable (m s) := hu.inf (hv s)
  have ht (x) : Tendsto (fun s => step k s f x) (𝓝[>] (0:ℝ)) (𝓝 (b x)) := by
    simpa only [step,zero_smul,zero_add,add_zero,smul_eq_mul,div_eq_inv_mul] using
      (hd x).tendsto_slope_zero_right
  have hr (x) : Tendsto (fun s => m s x) (𝓝[>] (0:ℝ)) (𝓝 (u x)) := by
    have hl : Tendsto (fun s => v s x) (𝓝[>] (0:ℝ)) (𝓝 (u x)) :=
      ((ht x).const_sub (a x)).abs
    simpa only [m,min_self] using (tendsto_const_nhds (x:=u x)).min hl
  have hh : Tendsto (fun s => ∫ x, m s x) (𝓝[>] (0:ℝ)) (𝓝 (gap a b)) := by
    refine tendsto_integral_filter_of_dominated_convergence u
      (Eventually.of_forall fun s => (hm s).aestronglyMeasurable)
      (Eventually.of_forall fun s => ae_of_all _ fun x => ?_) hu (ae_of_all _ hr)
    have hm₀ : 0 ≤ m s x := le_min (abs_nonneg _) (abs_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg hm₀]
    exact min_le_left _ _
  have h₀ : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h₁ : Tendsto (fun s => K+c*s) (𝓝[>] (0:ℝ)) (𝓝 K) := by
    simpa using (h₀.const_mul c).const_add K
  apply le_of_tendsto_of_tendsto hh h₁
  filter_upwards [self_mem_nhdsWithin] with s h
  exact (integral_mono (hm s) (hv s) (fun _ => min_le_right _ _)).trans (hs s h)

#print axioms gap_limit

end Glide
end
end Landau.Sharp
