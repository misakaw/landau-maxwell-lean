module
public import Sharp.ScoreChart29Read
public import Sharp.PinForm29Lift
public import Sharp.AxialMix29Joint
public import Sharp.LogSupport29Shear
public import Sharp.Lyre29Tilt
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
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

def score (k : Fin (q+1)) (c : ℝ) (v x y : Space (q+1)) :=
  dilation q * PinForm.slope E c (offset k v)
    (transverse k (v k) x y) (axial k (v k) x y)

theorem transverse_cont (k : Fin (q+1)) (a : ℝ) (x : Space (q+1)) :
    Continuous (transverse k a x) := by
  unfold transverse
  fun_prop

theorem score_lp (hm : Chime.Moments ν) (hc : 0 < c) (k : Fin (q+1)) (v x : Space (q+1)) :
    MemLp (score E k c v x) 2 ν := by
  have ha : Poly 2 (axial k (v k) x) := axial_poly k (v k) x
  have he := PinForm.slope_lp (ν:=ν) E hc (offset k v) (transverse_cont k (v k) x).measurable
    ha.smooth.continuous.measurable (Lyre.poly_lp hm ha)
  unfold score
  exact he.const_mul (dilation q)

theorem score_units (hq : 0 < q) (k : Fin (q+1)) (c b : ℝ) (x y : Space (q+1)) :
    score E k c (input k b x) x (unscale k (input k b x) x 1 y) =
      dilation q * PinForm.slope E c (offset k (input k b x))
        (Tangent.first k (input k b x) y) (Tangent.last k (input k b x) y) := by
  rw [score,first_eq hq,last_eq hq]

#print axioms score_lp
#print axioms score_units

end ScoreChart
end
end Landau.Sharp
