module
public import Sharp.ScoreChart29Reported
public import Sharp.ScoreChart29Turn
public import Sharp.AxialMix29Risk
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace ScoreChart
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open ShadowLaw (unscale coldScale hotScale coldScale_pos hotScale_pos input)
open Tangent (side)
open scoped Matrix BigOperators NNReal
variable {q : ℕ} {k i : Fin (q+1)} {x v y : Space (q+1)}
  {z w : Space q} {a b c l s t : ℝ}

variable {S j D B : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] (E : PinForm.Ensemble Ω q)
  {m : ℝ≥0} {σ : ℝ → ℝ → Measure ℝ} {ν : Measure (Space (q+1))}
  {g : Space q → ℝ} {u h Y : Space q} {R : ℝ}
open PinForm (variance guarded slope)


theorem scale_error {V W : Ω → ℝ} (P : Measure Ω) (D : ℝ) :
    (∫ t, AxialMix.density P V t *
      (D*AxialMix.score P V t-D*AxialMix.score P W t)^2) =
      D^2 * ∫ t, AxialMix.error P V W t := by
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  unfold AxialMix.error
  ring

theorem cost (he : PinForm.Centered E) (hu : Units q a m S) (hσ : SpectralFamily q σ)
    (hr : r2 u = R) (h : Space q) (g : Space q → ℝ) (w : Space q) :
    let Y := u + Real.sqrt (S/2) • w
    (∫ t, fiberDensity (spectralDensity σ m) (factor q a • u) w t *
        discrepancy E a m S R h g u w t) ≤
      charge q S ((u ⬝ᵥ Y-g Y)^2) (r2 (u-h)) := by
  let Y := u + Real.sqrt (S/2) • w
  have hc := hu.positive
  have hv := PinForm.valid E hc (factor q a • u) w
  have hw := proposal_valid E hc a R h g Y
  obtain ⟨hi,hv'⟩ := spread E he hr (add_endpoint hu u w) m h g
  have h₁ := (AxialMix.risk hv hw hi).2
  have hh : 0 ≤ (10/3)/(m:ℝ)^3 := by positivity
  dsimp only
  rw [← PinForm.fiber_eq E (show 0 < m from hc) hσ]
  unfold discrepancy reported PinForm.slope
  rw [scale_error]
  exact (mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left hv' hh))
    (sq_nonneg (dilation q))).trans (hu.convert (u ⬝ᵥ Y-g Y) (r2_nonneg (u-h)))

#print axioms cost

end ScoreChart
end
end Landau.Sharp
