module
public import Sharp.BlurData28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur

open Landau.Dynamics Landau.Velocity.Atom

variable {x y z : Space d} {α β q δ : ℝ}

variable [NeZero d] {E : Experiment d} {ρ : Measure (Space d)}


theorem equal_temperatures (hd : 2 ≤ d) (hs : Standard μ) (hr : Standard ρ)
    (hm : ∀ i, diagonal μ i = diagonal ρ i) (x : Space d)
    (hh : 0 < h) (ht : 0 ≤ t) :
    tagLaw μ x h t = tagLaw ρ x h t := by
  have h₁ := CommonLinear.prescribed_law hd hs (dirac_second x) hh
  have h₂ := CommonLinear.prescribed_law hd hr (dirac_second x) hh
  have he : prescribed μ = prescribed ρ := by
    funext u i
    rw [prescribed,prescribed,diffusivity,diffusivity,hm]
  rw [← he] at h₂
  exact CommonLinear.prescribed_unique hs h₁ h₂ (by unfold tagLaw; rw [System.curve_zero,System.curve_zero]) ht

/-- The zero-noise endpoint is an exact equality of the two kernels
and does not use a formal Gaussian density of variance zero. -/
theorem unblurred (H : Interpolation ρ μ a 0) (x : Space d) (ht : 0 ≤ t) :
    tagLaw μ x 1 t = tagLaw ρ x 1 t :=
  equal_temperatures H.dim H.input H.ref
    (fun i => by rw [H.diag,H.blend]; ring) x zero_lt_one ht

theorem plane_zero {μ : Measure (Space 2)} (hs : Standard μ) (j : Fin 2)
    (he : diffusivity μ j = 0) (x : Space 2) (ht : 0 ≤ t) :
    tagLaw μ x 1 t = tagLaw (Moving.frame j) x 1 t :=
  unblurred (plane_data hs j he.symm zero_lt_one) x ht

theorem Interpolation.positive (H : Interpolation ρ μ a δ)
    (hδ : 0 < δ) (x : Space d) (ht : 0 < t) :
    tagLaw μ x 1 t = law (logMix (tagLaw ρ (a⁻¹ • x) 1 t) a (δ * scale t)) := by
  simpa only [smul_inv_smul₀ H.pos.ne'] using split H.dim H.ref H.input hδ H.pos.le H.blend
    H.diag (a⁻¹ • x) zero_lt_one ht

#print axioms plane_zero
#print axioms Interpolation.positive

end Blur

end
end Landau.Sharp
