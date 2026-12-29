module
public import Sharp.ScoreChart29Fine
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
open Tangent (offset first last floorVar)
variable {Ω : Type*} [MeasurableSpace Ω] (E : PinForm.Ensemble Ω q)
  {m : ℝ≥0} {σ : ℝ → ℝ → Measure ℝ} {ν : Measure (Space (q+1))}

set_option maxHeartbeats 500000

theorem log_density (hq : 0 < q) (hc : 0 ≤ c)
    (hσ : SpectralFamily q σ) (k : Fin (q+1)) (v y : Space (q+1)) :
    Real.log (LogSupport.density σ k c v y) =
      Real.log (jointDensity (spectralDensity σ (floorVar q c)) (offset k v)
        (Tangent.normalize k v 1 y)) -
      Real.log (Real.sqrt (Tangent.width q (v k)) ^ q * Tangent.height q) := by
  have hd := spectral_densities hσ (Tangent.floorVar_pos hq hc).ne'
  have ha : 0 < Real.sqrt (Tangent.width q (v k)) ^ q * Tangent.height q :=
    mul_pos (pow_pos (Real.sqrt_pos.mpr (Tangent.width_pos hq _)) _) (Tangent.height_pos hq)
  unfold LogSupport.density LogSupport.pullback
  rw [Tangent.shear_eq]
  exact Real.log_div (jointDensity_pos hd (offset k v) (Tangent.normalize k v 1 y)).ne' ha.ne'

theorem scaled {L M r p t C : ℝ} (j : ℝ)
    (h : L+r*t*p - (r*t)^2/(2*C) ≤ M) :
    L-j+t*(r*p)-t^2*(r^2/(2*C)) ≤ M-j := by
  linear_combination h

theorem log_lower (hq : 0 < q) (hc : 0 ≤ c)
    (hσ : SpectralFamily q σ) (k : Fin (q+1)) (b : ℝ) (x y : Space (q+1)) (t : ℝ) :
    let v := input k b x
    let f := LogSupport.density σ k c v
    let m := floorVar q c
    Real.log (f y) + t * score E k m v x (unscale k v x 1 y)
      - t^2*(dilation q^2/(2*(m:ℝ))) ≤ Real.log (f (y+(hotScale q*t) • e k)) := by
  dsimp only
  have hu := PinForm.joint_lower E (Tangent.floorVar_pos hq hc) hσ
    (offset k (input k b x)) (Tangent.first k (input k b x) y)
    (Tangent.last k (input k b x) y) (dilation q*t)
  rw [log_density hq hc hσ,log_density hq hc hσ,axis_shift,score_units E hq]
  exact scaled (r:=dilation q) (t:=t) _ hu

#print axioms log_density
#print axioms log_lower

end ScoreChart
end
end Landau.Sharp
