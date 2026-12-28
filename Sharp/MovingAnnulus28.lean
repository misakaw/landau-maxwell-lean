module
public import Sharp.MovingCriterion28
public import Sharp.SmallTunedTransfer28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Moving

open Landau.Velocity.Atom Landau.Dynamics

variable [NeZero d] {k : ℝ}

/-- Uniform strict negativity of the limiting branch increment on every
bounded set of rescaled labels. -/
def StrictOrder (d : ℕ) [NeZero d] : Prop :=
  ∀ j : Fin d, ∀ c : ℝ, 0 < c → ∀ M : ℝ, ∃ β : ℝ, 0 < β ∧
    ∀ θ ∈ Ioo (0:ℝ) 1, ∀ v : Space d, r2 v ≤ M →
      increment j c θ v ≤ -β*(1-θ)

theorem strictOrder_tangentOrder (hO : StrictOrder d) : TangentOrder d := by
  intro j c hc _ θ hθ v
  obtain ⟨β,hβ,hbound⟩ := hO j c hc (r2 v)
  have hv := hbound θ hθ v le_rfl
  have hnonneg : 0 ≤ β*(1-θ) := mul_nonneg hβ.le (sub_nonneg.mpr hθ.2.le)
  linarith

omit [NeZero d] in
/-- Away from the zero-diffusivity boundary, the rational tuned estimate
already gives the short-time cap. -/
theorem annulus_above_tuned (hd : 2 ≤ d)
    (hk : 7/25 * relaxationRate d ≤ k) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ν : Curve d, MomentFlow ν →
      (∀ i, k*t ≤ diffusivity (ν 0) i) →
        ScaledD ν t ≤ (d:ℝ)+1 := by
  filter_upwards [Small.cap_outside hd, self_mem_nhdsWithin] with t hcap ht ν hv hlow
  have hkt : (7/25 * relaxationRate d)*t ≤ k*t :=
    mul_le_mul_of_nonneg_right hk ht.le
  exact hcap ν hv (fun i => (hkt).trans (hlow i))

end Moving

end
end Landau.Sharp
