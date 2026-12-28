module
public import Sharp.MovingAnnulus28Tail
public import Sharp.SharpShortTime28
public import Sharp.TangentStrictOrder28
public import Sharp.ThinRelax28
public import Sharp.ThinTests28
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


/-- For every fixed positive slope, the exact sharp upper bound holds
uniformly outside the indicated cone, at sufficiently short times. -/
theorem annulus (hd : 2 ≤ d) (k : ℝ) (hk : 0 < k) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Safe d k t := by
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  exact Moving.annulus E hd (Moving.weight_control hd) (Moving.mixture_control hd E)
    (Tangent.strict_order hd) k hk

theorem moment_cap (hd : 2 ≤ d) {k : ℝ} (hk : 0 < k) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ν : Curve d, MomentFlow ν →
      (∀ i, k*t ≤ diffusivity (ν 0) i) → ScaledD ν t ≤ (d:ℝ)+1 :=
  annulus hd _ hk

theorem boundary_width (hd : 2 ≤ d) :
    StrictMono (width d) ∧ Tendsto (width d) (𝓝[>] (0:ℝ)) (𝓝[>] 0) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), Safe d (width d t) t :=
  ⟨width_mono d,shrink (annulus hd),safe_width (annulus hd _ zero_lt_one)⟩

variable [NeZero d]

theorem compact_cap (hd : 2 ≤ d) {k : ℝ} (hk : 0 < k) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ m : ℕ, ∀ x : Peak.Point m d, Peak.Valid x →
      (∀ i, k*t ≤ delta x i) → Peak.value x t ≤ (d:ℝ)+1 := by
  filter_upwards [self_mem_nhdsWithin,annulus hd _ (half_pos hk)] with t ht hh m x hx hk'
  exact relax hd hx ht hh (fun i => lt_of_lt_of_le
    (mul_lt_mul_of_pos_right (half_lt_self hk) ht) (hk' i))

/-- A potential strict violation in the small-time region must carry
o(t) total transverse energy, including the invisible temperature. -/
theorem boundary (hd : 2 ≤ d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ m : ℕ, ∀ x : Peak.Point m d, Peak.Valid x →
      (d:ℝ)+1 < Peak.value x t →
      ∃ i, ∑ j ∈ Finset.univ.erase i, Peak.temp x j ≤ order d*width d t*t := by
  filter_upwards [self_mem_nhdsWithin,(boundary_width hd).2.2] with t ht hh m x hx hv
  exact danger_label hd hx ht hh hv

theorem price_iff (hd : 2 ≤ d) :
    ∃ f : ℝ → ℝ, StrictMono f ∧ Tendsto f (𝓝[>] (0:ℝ)) (𝓝[>] 0) ∧
      ∃ h : ℝ, 0 < h ∧ ∀ b ∈ Ioc 0 h,
        (Twin.bestConstant d = (d:ℝ)+1 ↔ Tests d hd f b) := by
  obtain ⟨hm,hl,he⟩ := boundary_width hd
  exact ⟨_,hm,hl,cutoff hd he⟩

#print axioms moment_cap
#print axioms compact_cap
#print axioms boundary
#print axioms price_iff

end Thin

end
end Landau.Sharp
