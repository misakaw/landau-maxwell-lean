module
public import Sharp.ShiftMain28
public import Sharp.ShiftInformation28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom


variable {ε K δ I g : ℝ}

theorem scale_top (t : ℝ) : scale t ≤ 2*t := by
  unfold scale
  linarith only [Real.add_one_le_exp (-2*t)]

theorem absorb_algebra (hd : 2 ≤ d) (ht : 0 < t) (he : 0 < ε) (hk : 0 ≤ K)
    (hδ : 0 ≤ δ) (hi : 1/(4+2*K) ≤ scale t^2*I)
    (hg : g ≤ ε/(2*order d*(4+2*K)) * (order d*(δ/t))) :
    g ≤ ε * (δ * scale t * I) := by
  have hq := order_pos hd
  have hp := (scale_range ht).1
  calc
    g ≤ _ := hg
    _ = ε*δ/(2*t)*(1/(4+2*K)) := by field_simp
    _ ≤ ε*δ/scale t*(1/(4+2*K)) := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) hp (scale_top t)) (by positivity)
    _ ≤ ε*δ/scale t*(scale t^2*I) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by field_simp

variable [NeZero d]

/-- On each fixed cone, the transverse term consumes an arbitrarily
small fraction of the axial heat term. The time threshold precedes
the cardinality and the choice of the cloud. -/
theorem absorb (hd : 2 ≤ d) (he : 0 < ε) (hk : 0 ≤ K) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (ι : Type*) [Fintype ι] (A : Cloud ι d) (ν : Curve d),
      MomentFlow ν → ν 0 = A.start → Standard A.start →
      ∀ j : Fin d, MinDiffusion A.start (diffusivity A.start j) →
      diffusivity A.start j ≤ K * scale t →
      ∀ u : ι → Space d → ℝ, TagLogs A t u →
      DifferentiableAt ℝ (cloudEnergy A j t) 1 ∧
        deriv (cloudEnergy A j t) 1 ≤
          ε * (diffusivity A.start j * scale t * tagInfo A u j) := by
  have hq := order_pos hd
  have hε : 0 < ε/(2*order d*(4+2*K)) := by positivity
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  filter_upwards [self_mem_nhdsWithin,uniform_rays hd hε] with t ht hr
  intro ι _ A ν hv hA hs j hj hδ u hu
  have h := (hr j _ hs hj).cloud_bound hd hs ht (s := 1) zero_le_one
  rw [mul_one] at h
  exact ⟨h.1,absorb_algebra hd ht he hk hj.1 (scaled_info E hv hA hs ht hu hk hδ) h.2⟩

#print axioms absorb

end Shift

end
end Landau.Sharp
