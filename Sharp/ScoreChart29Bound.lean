module
public import Sharp.ScoreChart29Cost
public import Sharp.ScoreChart29Budget
public import Sharp.ScoreChart29Rotated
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
open Hinge (Fixed)
open FrameLaw (matrix Frame fixed)
open Flex (Mat)
variable {A D : Mat (q+1)}
variable {J : Space q ≃L[ℝ] Space q} {S : ℝ} {m : ℝ≥0}
  {Ω : Type*} [MeasurableSpace Ω] (E : PinForm.Ensemble Ω q)
open Tangent (offset first last)
variable {σ : ℝ → ℝ → Measure ℝ} {g : Space q → ℝ} {u h : Space q} {R : ℝ}
open Tangent (normalize floorVar)
open ShadowLaw (observation)

def squared (S : ℝ) (u : Space q) (g : Space q → ℝ) (w : Space q) :=
  (u ⬝ᵥ (u+Real.sqrt (S/2) • w) - g (u+Real.sqrt (S/2) • w))^2

theorem bound_slice (he : PinForm.Centered E)
    (hu : Units q a m S) (hσ : SpectralFamily q σ)
    (hj : Align.Orthogonal J) (hz : J z = factor q a • u)
    (hr : r2 u = R) (h : Space q) (g : Space q → ℝ) (w : Space q) :
    slice (spectralDensity σ m) z (lifted E J a m S R h g u) w ≤
      charge q S (squared S u g (J w)) (r2 (u-h)) := by
  rw [slice,turn_density hj,hz]
  exact cost E he hu hσ hr h g (J w)

theorem bound_lifted (he : PinForm.Centered E)
    (hu : Units q a m S) (hσ : SpectralFamily q σ)
    (hj : Align.Orthogonal J) (hz : J z = factor q a • u) (hr : r2 u = R)
    (hi : Integrable (lifted E J a m S R h g u) (joint (spectralDensity σ m) z))
    (hg : Integrable (squared S u g) (gaussian q)) :
    (∫ y, lifted E J a m S R h g u y ∂joint (spectralDensity σ m) z) ≤
      charge q S (∫ w, squared S u g w ∂gaussian q) (r2 (u-h)) := by
  have hm : 0 < m := hu.positive
  obtain ⟨hh,hc⟩ := charge_const q S hg (r2 (u-h))
  exact (average hj (spectral_densities hσ hm.ne') hi hh
    (bound_slice E he hu hσ hj hz hr h g)).trans hc.le

theorem bound_rotated (he : PinForm.Centered E) (ha : Fixed k A) (hc : 0 ≤ 2*l)
    (hu : Units q (input k b x k) (floorVar q (2*l)) S)
    (hr : r2 (side k (A *ᵥ x)) = r2 x)
    (hg : Measurable g) (hs : Integrable (squared S (side k (A *ᵥ x)) g) (gaussian q))
    (hi : Integrable (rotated_error E k A (input k b x) x (floorVar q (2*l)) h g)
      (observation k l (input k b x) x)) :
    (∫ y, rotated_error E k A (input k b x) x (floorVar q (2*l)) h g y
      ∂observation k l (input k b x) x) ≤
      charge q S (∫ w, squared S (side k (A *ᵥ x)) g w ∂gaussian q) (r2 (side k (A *ᵥ x)-h)) := by
  obtain ⟨σ,hσ⟩ := spectral_existence q
  obtain ⟨hh,ht⟩ := transfer_error E ha hc hu hσ hg hi
  exact ht.le.trans (bound_lifted E he hu hσ (block_isometry ha)
    (turn_offset ha b x) hr hh hs)

#print axioms bound_slice
#print axioms bound_rotated

end ScoreChart
end
end Landau.Sharp
