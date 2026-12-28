module
public import Sharp.ThinSmooth28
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

variable {f : ℝ → Space d → ℝ} {k : ℝ}

/-- A coordinate-free lower bound on the mean squared distance from
every line. The normalization by d−1 is the one in the equation. -/
def Away (μ : Measure (Space d)) (b : ℝ) : Prop :=
  ∀ w : Space d, r2 w = 1 → order d * b ≤ transverse μ w

theorem physical_transfer (hd : 2 ≤ d) (ht : 0 < t)
    (hf : testData f) (ha : Away (densityMeasure (f 0)) b) {C : ℝ}
    (hc : ∀ ξ : Curve d, MomentFlow ξ → (∀ i, b ≤ diffusivity (ξ 0) i) →
      ScaledD ξ t ≤ C) :
    ENNReal.ofReal (Real.exp (2*t)-1) * Paper.production (f t) ≤ ENNReal.ofReal C := by
  obtain ⟨ξ,i,w,hξ,hi,hw,he,h⟩ := realize hd hf
  have hδ := (mul_le_mul_iff_right₀ (order_pos hd)).mp ((ha w hw).trans_eq he)
  rw [← actual_eq hd hf ht,← h t ht]
  exact ENNReal.ofReal_le_ofReal (hc _ hξ (fun j => hδ.trans (hi.2.2 j)))

theorem original_cap (hd : 2 ≤ d) (hk : 0 < k) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ f : ℝ → Space d → ℝ, testData f →
      Away (densityMeasure (f 0)) (k*t) →
      ENNReal.ofReal (Real.exp (2*t)-1) * Paper.production (f t) ≤ (d:ℝ≥0∞)+1 := by
  filter_upwards [self_mem_nhdsWithin,annulus hd _ hk] with t ht hh f hf ha
  have h := physical_transfer hd ht hf ha (C := (d:ℝ)+1) hh
  simpa only [ENNReal.ofReal_add (Nat.cast_nonneg d) zero_le_one,
    ENNReal.ofReal_natCast, ENNReal.ofReal_one] using h

theorem original_outer (hd : 2 ≤ d) (ht : 0 < t) (hk : 16 ≤ k)
    (hf : testData f) (ha : Away (densityMeasure (f 0)) (k*t)) :
    ENNReal.ofReal (Real.exp (2*t)-1) * Paper.production (f t) ≤
      ENNReal.ofReal ((d:ℝ)+32/k) :=
  physical_transfer hd ht hf ha (fun _ hξ hδ => outer hξ ht hk hδ)

theorem violation_line (hd : 2 ≤ d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ f : ℝ → Space d → ℝ, testData f →
      (d:ℝ≥0∞)+1 < ENNReal.ofReal (Real.exp (2*t)-1) * Paper.production (f t) →
      ∃ w : Space d, r2 w = 1 ∧
        transverse (densityMeasure (f 0)) w < order d * (width d t * t) := by
  filter_upwards [self_mem_nhdsWithin,(boundary_width hd).2.2] with t ht hh f hf hv
  by_contra! hn
  have h := physical_transfer hd ht hf (b := width d t * t) hn (C := (d:ℝ)+1) hh
  rw [ENNReal.ofReal_add (Nat.cast_nonneg d) zero_le_one,
    ENNReal.ofReal_natCast,ENNReal.ofReal_one] at h
  exact hv.not_ge h

#print axioms original_cap
#print axioms original_outer
#print axioms violation_line

end Thin

end
end Landau.Sharp
