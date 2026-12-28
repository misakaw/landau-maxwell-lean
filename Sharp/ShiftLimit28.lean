module
public import Sharp.ShiftRadial28
public import Sharp.LinearBoundary28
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


variable [NeZero d] {j : Fin d} {τ A Z : ℕ → ℝ} {W : ℕ → Space d}
    {w : Space d} {ρ : ℕ → Measure (Space d)} {c z u R η : ℝ}

def branch (μ : Measure (Space d)) (j : Fin d) (t a : ℝ) (w : Space d) (z : ℝ) :=
  entropyAt (tagLaw μ (a • e j + (Real.sqrt t*z) • w) 1) t

theorem line_limit (hd : 2 ≤ d) (hs : ∀ᶠ n in atTop, Standard (ρ n))
    (hδ : ∀ᶠ n in atTop, MinDiffusion (ρ n) (diffusivity (ρ n) j))
    (ht : Tendsto τ atTop (𝓝[>] 0))
    (hc : Tendsto (fun n => diffusivity (ρ n) j / τ n) atTop (𝓝 c))
    (ha : Tendsto A atTop (𝓝 a)) (hw : Tendsto W atTop (𝓝 w))
    (hW : ∀ᶠ n in atTop, W n j = 0) (hz : Tendsto Z atTop (𝓝 z)) :
    Tendsto (fun n => branch (ρ n) j (τ n) (A n) (W n) (Z n) +
      ((d:ℝ)+1)/2 * Real.log (τ n)) atTop
        (𝓝 (Moving.H (Moving.tangent j c (line j a w z)))) := by
  have hm : Tendsto (fun n => line j (A n) (W n) (Z n)) atTop (𝓝 (line j a w z)) :=
    (ha.smul tendsto_const_nhds).add (hz.smul hw)
  refine (CommonLinear.limit hd hs hδ ht hc hm).congr' ?_
  filter_upwards [hW] with n hn
  rw [line_start _ _ hn]
  rfl

theorem line_diff (hd : 2 ≤ d) (hs : ∀ᶠ n in atTop, Standard (ρ n))
    (hδ : ∀ᶠ n in atTop, MinDiffusion (ρ n) (diffusivity (ρ n) j))
    (ht : Tendsto τ atTop (𝓝[>] 0))
    (hc : Tendsto (fun n => diffusivity (ρ n) j / τ n) atTop (𝓝 c))
    (ha : Tendsto A atTop (𝓝 a)) (hw : Tendsto W atTop (𝓝 w))
    (hW : ∀ᶠ n in atTop, W n j = 0) (hz : Tendsto Z atTop (𝓝 z)) (h : ℝ) :
    Tendsto (fun n => branch (ρ n) j (τ n) (A n) (W n) (Z n+h) -
      branch (ρ n) j (τ n) (A n) (W n) (Z n)) atTop
      (𝓝 (Moving.H (Moving.tangent j c (line j a w (z+h))) -
        Moving.H (Moving.tangent j c (line j a w z)))) := by
  have h₁ := line_limit hd hs hδ ht hc ha hw hW (hz.add_const h)
  have h₂ := line_limit hd hs hδ ht hc ha hw hW hz
  simpa only [add_sub_add_right_eq_sub] using h₁.sub h₂

#print axioms line_diff

end Shift

end
end Landau.Sharp
