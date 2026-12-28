module
public import Sharp.LinearFisher28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace CommonLinear

open Landau.Dynamics Landau.Velocity.Atom

variable {M : ℝ → Fin d → ℝ} {x : Space d} {f : Space d → ℝ} {C : ℝ}
    {ξ : Curve d}

variable [NeZero d] {j : Fin d}
    {τ : ℕ → ℝ} {V : ℕ → Space d} {v : Space d} {ρ : ℕ → Measure (Space d)} {c : ℝ}

/-- Entropy limit at arbitrary moving labels. No atom is required at
any of the labels, and the measures may vary along the sequence. -/
theorem limit (hd : 2 ≤ d) (hs : ∀ᶠ n in atTop, Standard (ρ n))
    (hδ : ∀ᶠ n in atTop, MinDiffusion (ρ n) (diffusivity (ρ n) j))
    (ht : Tendsto τ atTop (𝓝[>] 0))
    (hc : Tendsto (fun n => diffusivity (ρ n) j / τ n) atTop (𝓝 c))
    (hv : Tendsto V atTop (𝓝 v)) :
    Tendsto (fun n => entropyAt (tagLaw (ρ n) (Moving.start j (τ n) (V n)) 1) (τ n) +
      ((d:ℝ)+1)/2 * Real.log (τ n)) atTop (𝓝 (Moving.H (Moving.tangent j c v))) := by
  have hb : ∀ᶠ n in atTop, Moving.Good (Moving.output j (τ n) (ρ n) (V n)) ∧
      Moving.H (Moving.output j (τ n) (ρ n) (V n)) =
        entropyAt (tagLaw (ρ n) (Moving.start j (τ n) (V n)) 1) (τ n) +
          ((d:ℝ)+1)/2 * Real.log (τ n) := by
    filter_upwards [hs,hδ,ht.eventually self_mem_nhdsWithin,(Small.factor_one d ht).eventually
      (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with n hs' hδ' hn hr
    exact control hd hs' hn (le_of_lt hr) hδ' _
  have hm := Moving.continuous_H hd hs ht hc hv (hb.mono fun _ h => h.1)
  exact hm.2.2.2.congr' (hb.mono fun _ h => h.2)

#print axioms limit

end CommonLinear

end
end Landau.Sharp
