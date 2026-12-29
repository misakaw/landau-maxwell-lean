module
public import Sharp.ScoreChart29Bound
public import Sharp.ScalarRisk29Core
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 510000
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
open FrameLaw (matrix fixed)
open Flex (Mat)
variable {A D : Mat (q+1)}
variable {J : Space q ≃L[ℝ] Space q} {S : ℝ} {m : ℝ≥0}
  {Ω : Type*} [MeasurableSpace Ω] (E : PinForm.Ensemble Ω q)
open Tangent (offset first last)
variable {σ : ℝ → ℝ → Measure ℝ} {g : Space q → ℝ} {u h : Space q} {R : ℝ}
open Tangent (normalize floorVar)
open ShadowLaw (observation)
variable {μ : Measure (FrameLaw.Frame k)} {ν : Measure (Space (q+1))}
open FrameLaw (law rotated)
open ScalarRisk (direction)

theorem mixed_integrable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : Chime.Moments ν) (hc : 0 < c) (v x : Space (q+1)) (h : Space q)
    (hg : Measurable g) :
    Integrable (fun p : FrameLaw.Frame k × Space (q+1) =>
      rotated_error E k (matrix p.1) v x c h g p.2) (μ.prod ν) := by
  have hu := (score_lp E hm hc k v x).comp_measurePreserving (FrameLaw.right μ ν)
  have hv := (predictor_lp E (FrameLaw.moments (μ:=μ) hm) hc k (v k) x h hg).comp_measurePreserving
    (FrameLaw.left μ ν)
  exact (hu.sub hv).integrable_sq

theorem frame_bound [IsProbabilityMeasure μ] (he : PinForm.Centered E) (hc : 0 ≤ 2*l)
    (hu : Units q (input k b x k) (floorVar q (2*l)) S) (hx : x k = 0)
    (hm : Chime.Moments (observation k l (input k b x) x))
    (hg : Measurable g)
    (hs : ∀ O : FrameLaw.Frame k, Integrable (squared S (direction O x) g) (gaussian q))
    (hi : Integrable (fun O => ∫ w, squared S (direction O x) g w ∂gaussian q) μ)
    (hj : Integrable (fun O => r2 (direction O x-h)) μ) :
    let v := input k b x
    let m := floorVar q (2*l)
    let ν := observation k l v x
    let W := predictor E k (v k) m x h g
    MemLp W 2 (law μ ν) ∧
      (∫ u, (score E k m v x u.2-W (rotated u))^2 ∂μ.prod ν) ≤
        charge q S (∫ O, ∫ w, squared S (direction O x) g w ∂gaussian q ∂μ)
          (∫ O, r2 (direction O x-h) ∂μ) := by
  let v := input k b x
  let m := floorVar q (2*l)
  let π := observation k l v x
  let H : FrameLaw.Frame k × Space (q+1) → ℝ :=
    fun u => rotated_error E k (matrix u.1) v x m h g u.2
  have hp := predictor_lp E (FrameLaw.moments (μ:=μ) hm) hu.positive k (v k) x h hg
  have hF : Integrable H (μ.prod π) := mixed_integrable (μ:=μ) E hm hu.positive v x h hg
  have hv (O : FrameLaw.Frame k) :=
    bound_rotated (h:=h) (b:=b) (x:=x) (l:=l) E he (fixed O) hc hu
      (ScalarRisk.direction_norm_sq O x hx) hg (hs O)
  have hb := budget q S hi hj hF hv
  exact ⟨hp,hb⟩

#print axioms mixed_integrable
#print axioms frame_bound

end ScoreChart
end
end Landau.Sharp
