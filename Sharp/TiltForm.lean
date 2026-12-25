module
public import Sharp.RampEarly
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000



/-- m = 1/(d-1), s = 1 - exp(-2t). -/
def tiltSlope (m s : ℝ) := (11/100+3/20*s)*(1-10*m)
def flatBand (m s : ℝ) := (1+m)/2+(1-m)/2*s
def tiltBand (m s : ℝ) := flatBand m s + s*(1-s)*tiltSlope m s

def ridgeA (m : ℝ) := 3003/1000+11/20*m
def ridgeB (m : ℝ) := -(2876/1000)-93/100*m
def ridgeC (m : ℝ) := 843/1000+29/100*m
def ridge (m s : ℝ) := ridgeA m + ridgeB m*s+ridgeC m*s^2
def ridgeSource (m s : ℝ) :=
  (1+m)*(2*ridgeA m+3*ridgeB m*s+4*ridgeC m*s^2) + m*s*(ridge m s)^2

theorem ridge_pos {m s : ℝ} (hm : m ∈ Icc (0:ℝ) (1/5))
    (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ ridge m s := by
  have h := mul_nonneg (show 0 ≤ 2876/1000+93/100*m by linarith [hm.1])
    (sub_nonneg.mpr hs.2)
  unfold ridge ridgeA ridgeB ridgeC
  linarith only [h,hm.2,sq_nonneg s,mul_nonneg hm.1 (sq_nonneg s)]

theorem tilt_range {m s : ℝ} (hm : m ∈ Icc (0:ℝ) (1/10))
    (hs : s ∈ Icc (0:ℝ) 1) : tiltBand m s ∈ Ioc (0:ℝ) 1 := by
  have h₀ := hs.1
  have h₁ := sub_nonneg.mpr hs.2
  have h₂ := hm.1
  have h₃ : 0 ≤ 1-10*m := by linarith [hm.2]
  have ha : 0 ≤ 1-m := by linarith
  have hc : 0 ≤ tiltSlope m s := by unfold tiltSlope; positivity
  have hc' : tiltSlope m s ≤ 13/50 := by
    unfold tiltSlope
    exact (mul_le_of_le_one_right (by positivity) (by linarith)).trans (by linarith [hs.2])
  unfold tiltBand flatBand
  refine ⟨by positivity,?_⟩
  have hi := (mul_le_of_le_one_left hc hs.2).trans hc'
  linarith only [mul_nonneg h₁ (show 0 ≤ (1-m)/2-s*tiltSlope m s by linarith [hm.2])]

end
end Landau.Sharp
