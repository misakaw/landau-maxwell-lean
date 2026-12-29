module
public import Sharp.ScoreChart29Reported
public import Sharp.ScoreChart29Turn
public import Sharp.ScoreChart29Average
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4096

namespace ScoreChart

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

def rotated_error (k : Fin (q+1)) (A : Mat (q+1)) (v x : Space (q+1))
    (c : ℝ) (h : Space q) (g : Space q → ℝ) (y : Space (q+1)) :=
  (score E k c v x y - predictor E k (v k) c x h g (A *ᵥ y))^2

def lifted (J : Space q ≃L[ℝ] Space q) (a c S R : ℝ) (h : Space q)
    (g : Space q → ℝ) (u : Space q) (p : Space q × ℝ) :=
  discrepancy E a c S R h g u (J p.1) p.2

theorem lifted_meas (J : Space q ≃L[ℝ] Space q) (a c S R : ℝ) (h : Space q)
    (hg : Measurable g) (u : Space q) :
    Measurable (lifted E J a c S R h g u) :=
  discrepancy_meas E a c S R h hg u (J.continuous.measurable.comp measurable_fst)
    measurable_snd

theorem read_error (ha : Fixed k A) (hu : Units q (input k b x k) m S)
    (h : Space q) (g : Space q → ℝ) (y : Space (q+1)) :
    let v := input k b x
    rotated_error E k A v x m h g (unscale k v x 1 y) =
      lifted E (orthogonal ha) (v k) m S (r2 x) h g (side k (A *ᵥ x)) (normalize k v 1 y) := by
  have hm : 0 < m := hu.positive
  dsimp only
  rw [rotated_error,score_units E hu.dim,predictor,turn_first ha hu,turn_axial ha,
    last_eq hu.dim,turn_slope E (block_isometry ha) hm,turn_offset ha]
  rfl

theorem transfer_error (ha : Fixed k A) (hc : 0 ≤ 2*l)
    (hu : Units q (input k b x k) (floorVar q (2*l)) S)
    (hσ : SpectralFamily q σ) (hg : Measurable g)
    (hi : Integrable (rotated_error E k A (input k b x) x (floorVar q (2*l)) h g)
      (observation k l (input k b x) x)) :
    let v := input k b x
    let m := floorVar q (2*l)
    let F := lifted E (orthogonal ha) (v k) m S (r2 x) h g (side k (A *ᵥ x))
    let ν := joint (spectralDensity σ m) (offset k v)
    Integrable F ν ∧
      (∫ y, rotated_error E k A v x m h g y ∂observation k l v x) = (∫ y, F y ∂ν) := by
  let v := input k b x
  have hp : MeasurePreserving (normalize k v 1) (Moving.tangent k (2*l) v)
      (joint (spectralDensity σ (floorVar q (2*l))) (offset k v)) :=
    ⟨(Tangent.normalize_cont k v 1).measurable,Tangent.spectral_terminal hu.dim hc k v hσ⟩
  exact transfer (ShadowLaw.preserved k l v x) hp hi
    (lifted_meas E _ _ _ _ _ h hg _) (read_error E ha hu h g)

#print axioms read_error
#print axioms transfer_error

end ScoreChart
end
end Landau.Sharp
