module
public import Sharp.ThinGap28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Thin

open Landau.Dynamics Landau.Velocity.Atom


open Landau.Paper.TwoBeamAudit

variable {ι : Type*} {l : Filter ι} {τ : ι → ℝ} {ξ : ι → Curve d}
    {j : ι → Fin d} {f : ι → ℝ → Space d → ℝ}

/-- A convergent sequence of scaled productions need not approach its
limit from above. The least initial diffusivity divided by time must
still converge to zero if the limiting value is d + 1. -/
theorem ratio_of_gaps (hg : ∀ k, 0 < k → Gap d k)
    (ht : Tendsto τ l (𝓝[>] (0:ℝ))) (hξ : ∀ n, MomentFlow (ξ n))
    (hj : ∀ n, MinDiffusion (ξ n 0) (diffusivity (ξ n 0) (j n)))
    (hval : Tendsto (fun n => ScaledD (ξ n) (τ n)) l (𝓝 ((d:ℝ)+1))) :
    Tendsto (fun n => diffusivity (ξ n 0) (j n) / τ n) l (𝓝 0) := by
  have hp : ∀ᶠ n in l, 0 < τ n := ht.eventually self_mem_nhdsWithin
  apply tendsto_order.2
  constructor
  · intro k hk
    filter_upwards [hp] with n hn using lt_of_lt_of_le hk (div_nonneg (hj n).1 hn.le)
  intro k hk
  obtain ⟨ε,hε,he⟩ := hg k hk
  filter_upwards [hp,ht.eventually he,hval.eventually (lt_mem_nhds
    (sub_lt_self ((d:ℝ)+1) hε))] with n hn hh hv
  apply (div_lt_iff₀ hn).mpr
  by_contra! h
  exact hv.not_ge (hh _ (hξ n) (fun i => h.trans ((hj n).2.2 i)))

/-- A direction of concentration is allowed to depend on the initial
datum. The physical equation and original six conditions are unchanged. -/
theorem lines_of_gaps (hd : 2 ≤ d) (hg : ∀ k, 0 < k → Gap d k)
    (ht : Tendsto τ l (𝓝[>] (0:ℝ))) (hf : ∀ n, testData (f n))
    (hval : Tendsto (fun n => actual (f n) (τ n)) l (𝓝 ((d:ℝ)+1))) :
    ∃ w : ι → Space d, (∀ n, r2 (w n) = 1) ∧
      Tendsto (fun n => transverse (densityMeasure (f n 0)) (w n)/τ n) l (𝓝 0) := by
  choose ξ j w hξ hj hw he h using fun n => realize hd (hf n)
  have hh : Tendsto (fun n => ScaledD (ξ n) (τ n)) l (𝓝 ((d:ℝ)+1)) := by
    apply hval.congr'
    filter_upwards [ht.eventually self_mem_nhdsWithin] with n hn using (h n _ hn).symm
  refine ⟨w,hw,?_⟩
  have hl := (ratio_of_gaps hg ht hξ hj hh).const_mul (order d)
  rw [mul_zero] at hl
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  simp only [he,mul_div_assoc]

#print axioms ratio_of_gaps
#print axioms lines_of_gaps

end Thin

end
end Landau.Sharp
