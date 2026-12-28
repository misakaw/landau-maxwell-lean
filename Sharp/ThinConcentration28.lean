module
public import Sharp.ThinRigidity28
public import Sharp.MovingGap28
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

/-- The finite positive interval estimate and the large-ratio estimate
together exclude every fixed positive fraction of the natural scale. -/
theorem strict_gap (hd : 2 ≤ d) (k : ℝ) (hk : 0 < k) : Gap d k := by
  let _ : NeZero d := ⟨by omega⟩
  rcases le_total 64 k with hl|hl
  · exact gap_of_large hl
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  obtain ⟨ε,hε,hh⟩ := Moving.finite_ratio_gap E hd (Moving.weight_control hd)
    (Moving.mixture_control hd E) (Tangent.strict_order hd) k 64 hk hl
  refine gap_of_band ⟨ε,hε,?_⟩
  filter_upwards [hh] with t ht ξ hξ i hi hb hu
  exact ht ξ hξ (fun j => hb.trans (hi.2.2 j)) i hi hu

theorem smooth_gap (hd : 2 ≤ d) {k : ℝ} (hk : 0 < k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      restricted d (k*t) t ≤ (d:ℝ)+1-ε :=
  restricted_gap hd (strict_gap hd _ hk)

/-- Rigidity in the initial covariance of *all* asymptotically sharp
sequences in the original physical class. The data can vary with time
and the productions can converge to the optimal value from either side. -/
theorem concentration (hd : 2 ≤ d) {ι : Type*} {l : Filter ι}
    {τ : ι → ℝ} {f : ι → ℝ → Space d → ℝ}
    (ht : Tendsto τ l (𝓝[>] (0:ℝ))) (hf : ∀ n, testData (f n))
    (hval : Tendsto (fun n => (Real.exp (2*τ n)-1) *
      (Paper.production (f n (τ n))).toReal) l (𝓝 ((d:ℝ)+1))) :
    ∃ w : ι → Space d, (∀ n, r2 (w n) = 1) ∧
      Tendsto (fun n => (∫ v, r2 v - (vdot (w n) v)^2 ∂densityMeasure (f n 0))/τ n)
        l (𝓝 0) :=
  lines_of_gaps hd (strict_gap hd) ht hf hval

#print axioms strict_gap
#print axioms smooth_gap
#print axioms concentration

end Thin

end
end Landau.Sharp
