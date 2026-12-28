module
public import Sharp.BlurCurve28
public import Sharp.BlurSemigroup28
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


variable {ρ : Measure (Space d)}

theorem rates (hd : 2 ≤ d) (hc : a^2 = 1-δ)
    (hm : ∀ i, diagonal μ i = δ + a^2 * diagonal ρ i) (i : Fin d) :
    diffusivity μ i = δ + a^2 * diffusivity ρ i := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0:ℝ) < d-1 := by linarith
  rw [diffusivity,diffusivity,hm,order,hc]
  field_simp
  ring

variable [NeZero d]

/-- Split off an independent isotropic normal from a true point kernel.
Only the diagonal temperatures need interpolate. Initial distributions
may be singular and need not be coupled to each other. -/
theorem split (hd : 2 ≤ d) (hρ : Standard ρ) (hμ : Standard μ)
    (hδ : 0 < δ) (ha : 0 ≤ a) (hc : a^2 = 1-δ)
    (hm : ∀ i, diagonal μ i = δ + a^2 * diagonal ρ i)
    (x : Space d) (hh : 0 < h) (ht : 0 < t) :
    tagLaw μ (a • x) h t =
      law (logMix (tagLaw ρ x h t) a (δ * scale t)) := by
  have hc' := rates hd hc hm
  have hd1 : δ ≤ 1 := by linarith [sq_nonneg a]
  have hmin : MinDiffusion μ δ := by
    refine ⟨hδ.le,hd1,?_⟩
    intro i
    rw [hc' i]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (hρ.diffusivity_nonneg hd i))
  have hz : MinDiffusion ρ 0 := ⟨le_rfl,zero_le_one,hρ.diffusivity_nonneg hd⟩
  have hp : IsProbabilityMeasure (tagResidualCurve ρ 0 x t) :=
    (tagResidualSystem_linear_solution hρ hd hz.1 hz.2.2 x).prob t ht.le
  have hs := bandClock_pos_of_pos hd hz.1 hz.2.1 ht
  have hw := bandClock_pos_of_pos hd hδ.le hd1 ht
  have hb := mul_pos hδ (scale_range ht).1
  have hbw : δ * scale t + a^2 * bandClock d 0 t = bandClock d δ t := by
    rw [hc,bandClock,bandClock,scale]
    ring
  rw [CommonLinear.heat hd hμ hmin _ hh ht, CommonLinear.heat hd hρ hz _ hh ht,
    mix_scale (residual_scale ha hd hρ hμ hmin hc' x ht.le) hw,log_comp _ hs hb,hbw]

#print axioms split

end Blur

end
end Landau.Sharp
