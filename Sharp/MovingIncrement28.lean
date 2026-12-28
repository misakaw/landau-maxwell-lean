module
public import Sharp.MovingRegular28
public import Sharp.MovingZoom28
public import Sharp.MovingDrop28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Moving

open Landau.Velocity.Atom

variable {j i k : Fin d} {v w : Space d}


variable [NeZero d] {I : ℕ → Type*} [∀ n, Fintype (I n)]
  {B : ∀ n, Cloud (I n) d} {k : ∀ n, I n} {τ : ℕ → ℝ} {c θ : ℝ}

/-- The two positive-time observations are of the same label in the
same physical flow. The time ratio is fixed before the limit. -/
theorem increment_limit (hd : 2 ≤ d) (hs : ∀ n, Standard (B n).start)
    (hδ : ∀ n, MinDiffusion (B n).start (diffusivity (B n).start j))
    (ht : Tendsto τ atTop (𝓝[>] 0))
    (hc : Tendsto (fun n => diffusivity (B n).start j / τ n) atTop (𝓝 c))
    (hv : Tendsto (fun n => label j (τ n) ((B n).z (k n))) atTop (𝓝 v))
    (hθ : 0 < θ) :
    Tendsto (fun n => excess (tagFlow (B n) (k n)) θ (τ n)) atTop
      (𝓝 (increment j c θ v)) := by
  have h₁ := component_limit (B := B) (k := k) hd hs hδ ht hc hv
  have h₂ := component_limit (B := B) (k := k) hd hs hδ (time_mul hθ ht)
    (ratio_mul θ hc) (label_limit hθ hv)
  refine (h₂.sub h₁).congr' ?_
  filter_upwards [ht.eventually self_mem_nhdsWithin] with n hn
  unfold excess price
  rw [Real.log_mul hθ.ne' (show 0 < τ n from hn).ne']
  ring

variable {ι : Type*} [Fintype ι] {A : Cloud ι d}

theorem increment_identity (hd : 2 ≤ d) (hs : Standard A.start) (ht : 0 < t)
    (hθ : 0 < θ) (hR : 1/2 ≤ thermalFactor d t)
    (hR' : 1/2 ≤ thermalFactor d (θ*t))
    (hδ : MinDiffusion A.start (diffusivity A.start j)) (k : ι) :
    excess (tagFlow A k) θ t = H (component A j k (θ*t)) - H (component A j k t) := by
  rw [(component_control hd hs ht hR hδ k).2,
    (component_control hd hs (mul_pos hθ ht) hR' hδ k).2,Real.log_mul hθ.ne' ht.ne']
  unfold excess price
  ring

#print axioms increment_limit
#print axioms increment_identity

end Moving

end
end Landau.Sharp
