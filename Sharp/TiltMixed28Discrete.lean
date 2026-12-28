module
public import Sharp.TiltMixed28Budget
public import Sharp.AngleMix28Posterior
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace TiltMixed

open Landau.Dynamics Landau.Velocity.Atom

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}


open AngleMix

variable {n : ℕ} {w : Fin n → ℝ} {X : Type*} {R g S : Fin n → X → ℝ} {x : X}

def discrete (w : Fin n → ℝ) : Measure (Fin n) :=
  Measure.sum (fun i => ENNReal.ofReal (w i) • Measure.dirac i)

theorem discrete_expect (hw : ∀ i, 0 ≤ w i) (g : Fin n → ℝ) :
    (∫ i, g i ∂discrete w) = ∑ i, w i*g i := by
  rw [discrete,integral_sum_dirac (f:=g) (x:=fun i => i) (c:=fun i => ENNReal.ofReal (w i))
    (fun i => ENNReal.ofReal_ne_top)]
  simp [ENNReal.toReal_ofReal (hw _), smul_eq_mul, tsum_fintype]

theorem discrete_prob (hw : ∀ i, 0 ≤ w i) (hu : ∑ i, w i = 1) :
    IsProbabilityMeasure (discrete w) := by
  constructor
  rw [discrete,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [smul_apply,Measure.dirac_apply, Set.indicator_univ,Pi.one_apply,
    smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (s:=Finset.univ) (by intro i _; exact hw i),hu]
  norm_num

theorem discrete_lp (w g : Fin n → ℝ) : MemLp g 2 (discrete w) := by
  rw [memLp_two_iff_integrable_sq (measurable_of_finite g).aestronglyMeasurable,discrete]
  apply integrable_sum_dirac
  · intro i
    exact ENNReal.ofReal_ne_top
  exact summable_of_ne_finset_zero (s := Finset.univ) (by simp)

def bayes (w : Fin n → ℝ) (R : Fin n → X → ℝ) (x : X) :=
  discrete fun i => posteriorWeight w R i x

structure Positive (w : Fin n → ℝ) (R : Fin n → X → ℝ) (x : X) : Prop where
  entry : ∀ i, 0 ≤ w i*R i x
  pos : 0 < density w R x

theorem Positive.weights (h : Positive w R x) (i : Fin n) :
    0 ≤ posteriorWeight w R i x :=
  div_nonneg (h.entry i) h.pos.le

theorem Positive.prob (h : Positive w R x) : IsProbabilityMeasure (bayes w R x) :=
  discrete_prob h.weights (posteriorWeight_sum w R x h.pos.ne')

theorem Positive.expect (h : Positive w R x) (g : Fin n → X → ℝ) :
    (∫ i, g i x ∂bayes w R x) = AngleMix.posterior w R g x := by
  rw [bayes,discrete_expect h.weights,posterior_eq_sum_weights]

theorem Positive.numerator_eq (h : Positive w R x) (g : Fin n → X → ℝ) :
    numerator w R g x = density w R x*(∫ i, g i x ∂bayes w R x) := by
  rw [h.expect,reconstruct_numerator _ _ _ x h.pos.ne']

#print axioms Positive.prob
#print axioms Positive.numerator_eq

end TiltMixed

end
end Landau.Sharp
