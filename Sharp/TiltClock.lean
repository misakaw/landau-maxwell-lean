module
public import Sharp.TiltBox
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000



def tiltClock (m t : ℝ) := scale t * tiltBand m (scale t)
def tiltMean (m t : ℝ) := (1+4*m*(1-scale t))/scale t
def tiltSpeed (m s : ℝ) :=
  tiltBand m s + s*((1-m)/2+(1-2*s)*tiltSlope m s+s*(1-s)*(3/20)*(1-10*m))

theorem tiltClock_ac (m t : ℝ) :
    AbsolutelyContinuousOnInterval (tiltClock m) 0 t := by
  apply ContDiffOn.absolutelyContinuousOnInterval
  unfold tiltClock tiltBand flatBand tiltSlope scale
  fun_prop

theorem tilt_deriv (m t : ℝ) : deriv (tiltClock m) t =
    2*(1-scale t)*tiltSpeed m (scale t) := by
  have hs : HasDerivAt scale (2*(1-scale t)) t := by
    have he := ((hasDerivAt_id' t).const_mul (-2)).exp
    unfold scale
    convert he.const_sub 1 using 1
    ring
  have hi := hasDerivAt_id' (scale t)
  have hv : HasDerivAt (fun s => s * tiltBand m s) (tiltSpeed m (scale t)) (scale t) := by
    have ha := (hi.const_mul ((1-m)/2)).const_add ((1+m)/2)
    have hb := ((hi.const_mul (3/20)).const_add (11/100)).mul_const (1-10*m)
    have hc := hi.mul (ha.add ((hi.mul (hi.const_sub 1)).mul hb))
    convert hc using 1
    · funext x; simp [tiltBand,flatBand,tiltSlope]
    · simp only [tiltSpeed,tiltBand,tiltSlope,flatBand,Pi.mul_apply,Pi.add_apply]
      ring
  exact (hv.comp t hs).deriv.trans (mul_comm _ _)

theorem tilt_rule {d : ℕ} {m t : ℝ} (hd : 2 ≤ d) (ht : 0 < t)
    (hm : m ∈ Icc (0:ℝ) (1/10)) :
    deriv (tiltClock m) t/2 + tiltClock m t +
      (1+m)*tiltClock m t*(tiltClock m t*tiltMean m t-1) ≤
        lowerCoeff d ((1+m)/2) t := by
  obtain ⟨hs,hs'⟩ := scale_range ht
  have h := tilt_certificate hm ⟨hs.le,hs'.le⟩
  have hc := mul_le_mul_of_nonneg_left h (mul_nonneg hs.le (sub_nonneg.mpr hs'.le))
  have hr : thermalFactor d t ≤ (1-scale t)^2 := by
    simpa [scale] using thermalFactor_le_sq hd t ht.le
  have hr' := mul_le_mul_of_nonneg_left hr (show 0 ≤ 1-(1+m)/2 by linarith [hm.2])
  have he : tiltClock m t * tiltMean m t =
      tiltBand m (scale t)*(1+4*m*(1-scale t)) := by unfold tiltClock tiltMean; field_simp
  rw [he,tilt_deriv]
  unfold tiltClock tiltSpeed lowerCoeff tiltBand flatBand
  unfold tiltBand flatBand at hc
  linarith only [hc,hr']

#print axioms tilt_rule

end
end Landau.Sharp
