module
public import Sharp.ScoreChart29Proposal
public import Sharp.ScoreChart29Fine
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

variable {S j D B : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] (E : PinForm.Ensemble Ω q)
  {m : ℝ≥0} {σ : ℝ → ℝ → Measure ℝ} {ν : Measure (Space (q+1))}
  {g : Space q → ℝ} {u h Y : Space q} {R : ℝ}
open PinForm (variance guarded slope)


/-- Score based on the transverse observation and the normalized hot coordinate. -/
def reported (a c R : ℝ) (h : Space q) (g : Space q → ℝ) (Y : Space q) (t : ℝ) :=
  dilation q * AxialMix.score E.law (proposal E a c R h g Y) t

def predictor (k : Fin (q+1)) (a c : ℝ) (x : Space (q+1)) (h : Space q)
    (g : Space q → ℝ) (y : Space (q+1)) :=
  reported E a c (r2 x) h g (side k y) (axial k a x y)

def discrepancy (a c S R : ℝ) (h : Space q) (g : Space q → ℝ) (u w : Space q) (t : ℝ) :=
  (dilation q * slope E c (factor q a • u) w t -
    reported E a c R h g (u + Real.sqrt (S/2) • w) t)^2

theorem report_meas {X : Type*} [MeasurableSpace X] {Y : X → Space q} {t : X → ℝ}
    (a c R : ℝ) (h : Space q) (hg : Measurable g) (hy : Measurable Y) (ht : Measurable t) :
    Measurable (fun x => reported E a c R h g (Y x) (t x)) := by
  let H := fun x => proposal E a c R h g (Y x)
  have hf : Measurable (Function.uncurry H) := PinForm.pull (proposal_meas E a c R h hg) hy
  exact measurable_const.mul (AxialMix.measurable_score (F:=H) E.law hf ht)

theorem predictor_lp (hm : Chime.Moments ν) (hc : 0 < c) (k : Fin (q+1)) (a : ℝ)
    (x : Space (q+1)) (h : Space q) (hg : Measurable g) :
    MemLp (predictor E k a c x h g) 2 ν := by
  let H := fun y => proposal E a c (r2 x) h g (side k y)
  have hy : Measurable (side k) := by unfold side; fun_prop
  have hf : Measurable (Function.uncurry H) :=
    PinForm.pull (proposal_meas E a c (r2 x) h hg) hy
  have hv : ∀ y, AxialMix.Valid c (H y) := fun _ => proposal_valid E hc _ _ _ _ _
  have ha := axial_poly k a x
  have hh := AxialMix.score_lp (F:=H) (ν:=ν) (u:=axial k a x) E.law hf hv
    ha.smooth.continuous.measurable (Lyre.poly_lp hm ha)
  exact hh.const_mul (dilation q)

theorem discrepancy_meas {X : Type*} [MeasurableSpace X] {w : X → Space q} {t : X → ℝ}
    (a c S R : ℝ) (h : Space q) (hg : Measurable g) (u : Space q) (hw : Measurable w)
    (ht : Measurable t) :
    Measurable (fun x => discrepancy E a c S R h g u (w x) (t x)) := by
  let H := fun x => variance E c (factor q a • u) (w x)
  have hf : Measurable (Function.uncurry H) :=
    PinForm.pull (PinForm.variance_meas E c (factor q a • u)) hw
  have hh := AxialMix.measurable_score (F:=H) E.law hf ht
  have hy : Measurable (fun x => u + Real.sqrt (S/2) • w x) := by fun_prop
  exact ((measurable_const.mul hh).sub (report_meas E a c R h hg hy ht)).pow_const 2

#print axioms predictor_lp
#print axioms discrepancy_meas

end ScoreChart
end
end Landau.Sharp
