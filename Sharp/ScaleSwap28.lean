module
public import Sharp.PlaneAxis28
public import Sharp.BlurAxis28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open Landau.Velocity.Atom
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.style.haveILetI false

namespace ScaleSwap

private theorem prescribed_10_0 (r : ℝ) :
    prescribed (Moving.frame (1 : Fin 2)) r (0 : Fin 2) =
      prescribed (Moving.frame (0 : Fin 2)) r (1 : Fin 2) := by
  unfold prescribed
  rw [Moving.other (by decide : (0 : Fin 2) ≠ 1),
    Moving.other (by decide : (1 : Fin 2) ≠ 0)]

private theorem prescribed_10_1 (r : ℝ) :
    prescribed (Moving.frame (1 : Fin 2)) r (1 : Fin 2) =
      prescribed (Moving.frame (0 : Fin 2)) r (0 : Fin 2) := by
  unfold prescribed
  rw [Moving.base (1 : Fin 2), Moving.base (0 : Fin 2)]

private theorem source_10 (a b r : ℝ) :
    clockSource (Moving.frame (1 : Fin 2)) a b r =
      clockSource (Moving.frame (0 : Fin 2)) a b r := by
  unfold clockSource
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [clockCross, prescribed_10_0, prescribed_10_1]
  ring

private theorem axisSource_10_0 (a b r : ℝ) :
    clockAxisSource (Moving.frame (1 : Fin 2)) (0 : Fin 2) a b r =
      clockAxisSource (Moving.frame (0 : Fin 2)) (1 : Fin 2) a b r := by
  unfold clockAxisSource
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [clockCross, prescribed_10_0, prescribed_10_1]
  ring

private theorem axisSource_10_1 (a b r : ℝ) :
    clockAxisSource (Moving.frame (1 : Fin 2)) (1 : Fin 2) a b r =
      clockAxisSource (Moving.frame (0 : Fin 2)) (0 : Fin 2) a b r := by
  unfold clockAxisSource
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [clockCross, prescribed_10_0, prescribed_10_1]
  ring

private theorem coordinate_clock_eq (a b : ℝ) (i j : Fin 2) :
    clockCoordinate (Moving.frame j) i a b =
      clockCoordinate (Moving.frame (0 : Fin 2)) (if i = j then 0 else 1) a b := by
  fin_cases j <;> fin_cases i
  · rfl
  · rfl
  · change clockCoordinate (Moving.frame (1 : Fin 2)) (0 : Fin 2) a b =
      clockCoordinate (Moving.frame (0 : Fin 2)) (1 : Fin 2) a b
    unfold clockCoordinate clockAxisMean
    unfold clockDeficit
    unfold clockDefect
    have haxis : clockAxisSource (Moving.frame (1 : Fin 2)) (0 : Fin 2) a b =
        clockAxisSource (Moving.frame (0 : Fin 2)) (1 : Fin 2) a b := by
      funext r
      exact axisSource_10_0 a b r
    have hsource : clockSource (Moving.frame (1 : Fin 2)) a b =
        clockSource (Moving.frame (0 : Fin 2)) a b := by
      funext r
      exact source_10 a b r
    rw [haxis, hsource]
    simp [Blur.frame_diag]
  · change clockCoordinate (Moving.frame (1 : Fin 2)) (1 : Fin 2) a b =
      clockCoordinate (Moving.frame (0 : Fin 2)) (0 : Fin 2) a b
    unfold clockCoordinate clockAxisMean
    unfold clockDeficit
    unfold clockDefect
    have haxis : clockAxisSource (Moving.frame (1 : Fin 2)) (1 : Fin 2) a b =
        clockAxisSource (Moving.frame (0 : Fin 2)) (0 : Fin 2) a b := by
      funext r
      exact axisSource_10_1 a b r
    have hsource : clockSource (Moving.frame (1 : Fin 2)) a b =
        clockSource (Moving.frame (0 : Fin 2)) a b := by
      funext r
      exact source_10 a b r
    rw [haxis, hsource]
    simp [Blur.frame_diag]

private theorem speed_swap (t : ℝ) (ht : 0 < t) (i : Fin 2) :
    clockCoordSpeed (le_rfl : 2 ≤ 2) (Beams.standard (1 : Fin 2)) i t =
      clockCoordSpeed (le_rfl : 2 ≤ 2) (Beams.standard (0 : Fin 2))
        (if i = (1 : Fin 2) then 0 else 1) t := by
  have h1 := clock_coordinate_mixed (le_rfl : 2 ≤ 2)
    (Beams.standard (1 : Fin 2)) i ht
  have h0 := clock_coordinate_mixed (le_rfl : 2 ≤ 2)
    (Beams.standard (0 : Fin 2)) (if i = (1 : Fin 2) then 0 else 1) ht
  have hfun : (fun z : ℝ × ℝ =>
      clockRect (clockCoordinate (Moving.frame (1 : Fin 2)) i) t z.1 z.2) =
      fun z => clockRect (clockCoordinate (Moving.frame (0 : Fin 2))
        (if i = (1 : Fin 2) then 0 else 1)) t z.1 z.2 := by
    funext z
    simp only [clockRect]
    simp_rw [coordinate_clock_eq _ _ i (1 : Fin 2)]
  have h0' : Tendsto (fun z : ℝ × ℝ =>
      clockRect (clockCoordinate (Moving.frame (1 : Fin 2)) i) t z.1 z.2)
      clockFilter (𝓝 (clockCoordSpeed (le_rfl : 2 ≤ 2)
        (Beams.standard (0 : Fin 2)) (if i = (1 : Fin 2) then 0 else 1) t)) := by
    rw [hfun]
    exact h0
  letI : NeBot clockFilter := by
    unfold clockFilter
    infer_instance
  exact tendsto_nhds_unique h1 h0'

theorem hot_residual_swap (t B : ℝ) (ht : 0 < t) (j : Fin 2) :
    clockResidual (le_rfl : 2 ≤ 2) (Beams.standard j) t j B =
      clockResidual (le_rfl : 2 ≤ 2) (Beams.standard (0 : Fin 2)) t 0 B := by
  fin_cases j
  · rfl
  · have hs := speed_swap t ht (1 : Fin 2)
    have hspeed : clockCoordSpeed (le_rfl : 2 ≤ 2) (Beams.standard (1 : Fin 2))
        (1 : Fin 2) t = clockCoordSpeed (le_rfl : 2 ≤ 2)
          (Beams.standard (0 : Fin 2)) (0 : Fin 2) t := by
      simpa using hs
    have hd1 : diagonal (Beams.pair (1 : Fin 2)).start (1 : Fin 2) = 2 := by
      simpa [Moving.frame] using (Blur.frame_diag (1 : Fin 2) (1 : Fin 2))
    have hd0 : diagonal (Beams.pair (0 : Fin 2)).start (0 : Fin 2) = 2 := by
      simpa [Moving.frame] using (Blur.frame_diag (0 : Fin 2) (0 : Fin 2))
    simp [clockResidual, hspeed, hd1, hd0, clockVar, clockVarHalf, clockTemp]

theorem cold_residual_swap (t B : ℝ) (ht : 0 < t) (j i : Fin 2) (hij : i ≠ j) :
    clockResidual (le_rfl : 2 ≤ 2) (Beams.standard j) t i B =
      clockResidual (le_rfl : 2 ≤ 2) (Beams.standard (0 : Fin 2)) t 1 B := by
  fin_cases j
  · fin_cases i
    · exact (hij (by rfl)).elim
    · rfl
  · fin_cases i
    · have hs := speed_swap t ht (0 : Fin 2)
      have hspeed : clockCoordSpeed (le_rfl : 2 ≤ 2) (Beams.standard (1 : Fin 2))
          (0 : Fin 2) t = clockCoordSpeed (le_rfl : 2 ≤ 2)
            (Beams.standard (0 : Fin 2)) (1 : Fin 2) t := by
        simpa using hs
      have hd1 : diagonal (Beams.pair (1 : Fin 2)).start (0 : Fin 2) = 0 := by
        simpa [Moving.frame] using (Blur.frame_diag (1 : Fin 2) (0 : Fin 2))
      have hd0 : diagonal (Beams.pair (0 : Fin 2)).start (1 : Fin 2) = 0 := by
        simpa [Moving.frame] using (Blur.frame_diag (0 : Fin 2) (1 : Fin 2))
      simp [clockResidual, hspeed, hd1, hd0, clockVar, clockVarHalf, clockTemp]
    · exact (hij (by rfl)).elim

end ScaleSwap

end
end Landau.Sharp
