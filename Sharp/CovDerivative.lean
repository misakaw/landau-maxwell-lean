module
public import Sharp.CovClock
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


def cvClock (m δ t : ℝ) := scale t^2*cvNum m δ (scale t) / cvDen (scale t)
def cvTrace (m t : ℝ) := cvMean m (scale t)/scale t^2

theorem cv_clock_ac (m δ t : ℝ) :
    AbsolutelyContinuousOnInterval (cvClock m δ) 0 t := by
  apply ContDiffOn.absolutelyContinuousOnInterval
  have hh (x : ℝ) : cvDen (scale x) ≠ 0 :=
    (cv_den_pos (sub_le_self _ (Real.exp_pos _).le)).ne'
  apply ContDiff.contDiffOn (s := uIcc 0 t)
  unfold cvClock
  apply ContDiff.div _ _ hh
  · unfold cvNum cvDen scale
    fun_prop
  · unfold cvDen scale
    fun_prop

theorem cv_clock_der (m δ t : ℝ) :
    deriv (cvClock m δ) t =
    (cvMotion m δ (scale t)/cvDen (scale t)^2)*(2*(1-scale t)) := by
  let s := scale t
  have hs : HasDerivAt scale (2*(1-scale t)) t := by
    have he := ((hasDerivAt_id' t).const_mul (-2)).exp
    unfold scale
    convert he.const_sub 1 using 1
    ring
  have hi := hasDerivAt_id' s
  have hd : HasDerivAt cvDen (-289+200*s) s := by
    convert ((hi.const_mul 289).const_sub 300).add ((hi.pow 2).const_mul 100) using 1
    · rfl
    · ring
  have hn : HasDerivAt (cvNum m δ) (cvChange m δ s) s := by
    have hu := hi.const_sub 1
    have hp := ((hu.pow 2).const_mul (3*δ)).sub (hu.const_mul (3*m))
    convert ((hi.const_mul 189).const_sub 300).add (hd.mul hp) using 1
    · rfl
    · simp only [cvChange, Pi.sub_apply, Pi.pow_apply]
      ring
  have hb : cvDen s ≠ 0 := (cv_den_pos (by unfold s scale; exact sub_le_self _ (Real.exp_pos _).le)).ne'
  have hf : HasDerivAt (fun x => x^2*cvNum m δ x/cvDen x)
      (cvMotion m δ s/cvDen s^2) s := by
    convert (((hi.pow 2).mul hn).div hd hb) using 1
    · simp only [cvMotion,Pi.mul_apply,Pi.pow_apply]
      ring
  exact (hf.comp t hs).deriv

end
end Landau.Sharp
