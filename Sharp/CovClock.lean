module
public import Sharp.MovingWidth
public import Sharp.TiltPhysical
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


def cvDen (s : ℝ) := 300-289*s+100*s^2
def cvNum (m δ s : ℝ) := 300-189*s+cvDen s*(3*δ*(1-s)^2-3*m*(1-s))
def cvChange (m δ s : ℝ) :=
  -189 + (-289+200*s)*(3*δ*(1-s)^2-3*m*(1-s)) + cvDen s*(-6*δ*(1-s)+3*m)
def cvMean (m s : ℝ) := s+m*(1-s)*(3*s+(1-s)^2)
def cvMotion (m δ s : ℝ) :=
  (2*s*cvNum m δ s+s^2*cvChange m δ s)*cvDen s-s^2*cvNum m δ s*(-289+200*s)

theorem cv_den_pos {s : ℝ} (hs : s ≤ 1) : 0 < cvDen s := by
  unfold cvDen
  linarith only [hs,sq_nonneg s]

theorem cv_num_pos {m δ s : ℝ} (hm : m ∈ Icc (0:ℝ) (1/6))
    (hd : 0 ≤ δ) (hs : s ∈ Icc (0:ℝ) 1) : 0 < cvNum m δ s := by
  have ha := cv_den_pos hs.2
  have hu := sub_nonneg.mpr hs.2
  have hh : -(1/2) ≤ 3*δ*(1-s)^2-3*m*(1-s) := by
    linarith only [hs.1,mul_le_mul_of_nonneg_right hm.2 hu,
      mul_nonneg hd (sq_nonneg (1-s))]
  unfold cvNum
  have ht : cvDen s ≤ 300-189*s := by
    unfold cvDen
    linarith only [mul_nonneg hs.1 hu]
  linarith only [ha,ht,mul_le_mul_of_nonneg_left hh ha.le]

end
end Landau.Sharp
