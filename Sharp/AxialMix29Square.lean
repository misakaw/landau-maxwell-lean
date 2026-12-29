module
public import Sharp.AxialMix29Estimate
public import Sharp.Veil29MeasureScore
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace AxialMix
variable {d : ℕ}

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular Landau.Velocity.Walk
open ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V W : Ω → ℝ} {c v a b x y : ℝ}
open Veil29 (jointScaleDensity jointScaleScore jointScaleScoreNumerator
  jointScaleComponent jointScalePath)

def root (V : Ω → ℝ) (o : Ω) := Real.sqrt (V o)

def error (P : Measure Ω) (V W : Ω → ℝ) (x : ℝ) :=
  density P V x * (score P V x-score P W x)^2

theorem Valid.zero (hv : Valid c V) (W : Ω → ℝ) (o : Ω) :
    jointScalePath (root V) (root W) 0 o ^ 2 = V o := by
  simp only [jointScalePath,zero_mul,add_zero,root,Real.sq_sqrt (hv.positive _).le]

theorem Valid.density_zero (hv : Valid c V) (P : Measure Ω) (W : Ω → ℝ) (x : ℝ) :
    jointScaleDensity P (root V) (root W) 0 (embed x) = density P V x := by
  simp only [jointScaleDensity,jointScaleComponent,hv.zero,density,normal]

theorem Valid.score_zero (hv : Valid c V) (P : Measure Ω) (W : Ω → ℝ) (x : ℝ) :
    jointScaleScore P (root V) (root W) 0 (embed x) = score P V x := by
  simp only [jointScaleScore,jointScaleScoreNumerator,hv.density_zero,jointScaleComponent,hv.zero,
    score,numerator,normal]
  rfl

theorem root_bound (hv : Valid c V) (hw : Valid c W) (o : Ω) :
    (root W o-root V o)^2 ≤ (W o-V o)^2/(4*c) := by
  have hc := hv.pos
  have he : W o-V o = (root W o-root V o)*(root W o+root V o) := by
    rw [mul_comm,← sq_sub_sq,root,root,Real.sq_sqrt (hv.positive _).le,Real.sq_sqrt (hw.positive _).le]
  have hh : 2*Real.sqrt c ≤ root W o+root V o := by
    rw [two_mul]
    exact add_le_add (Real.sqrt_le_sqrt (hw.lower o)) (Real.sqrt_le_sqrt (hv.lower o))
  rw [he,mul_pow,le_div_iff₀ (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [mul_pow,Real.sq_sqrt hc.le,show (2:ℝ)^2 = 4 by norm_num] using
    pow_le_pow_left₀ (by positivity) hh 2

theorem root_int (hv : Valid c V) (hw : Valid c W)
    (hi : Integrable (fun o => (W o-V o)^2) P) :
    Integrable (fun o => (root W o-root V o)^2) P := by
  have hm : Measurable (fun o => (root W o-root V o)^2) :=
    (hw.meas.sqrt.sub hv.meas.sqrt).pow_const 2
  apply (hi.div_const (4*c)).mono' hm.aestronglyMeasurable
  filter_upwards with o
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact root_bound hv hw o

theorem unique_axis : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
    volume volume := (volume_preserving_funUnique (Fin 1) ℝ).symm _

#print axioms root_int
#print axioms unique_axis

end AxialMix
end
end Landau.Sharp
