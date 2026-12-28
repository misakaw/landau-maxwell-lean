module
public import Sharp.SmallRate28
public import Sharp.ChordTagged
public import Sharp.AtomicWindow
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

variable {ρ : Measure (Space d)} {δ β : ℝ}

theorem clock_half_identity (hd : 2 ≤ d) (μ : Measure (Space d)) (t : ℝ) (i : Fin d) :
    clockVarHalf μ t i = 2*diagonal μ i*(Real.exp (-2*t)^2-thermalFactor d t)
      + 2*thermalFactor d t*diffusivity μ i := by
  have hq := order_pos hd
  unfold clockVarHalf clockTemp diffusivity relaxationRate
  field_simp
  unfold order
  ring

theorem clock_price_nonneg (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (I : Space d) : 0 ≤ clockPrice hd hs t I (clockProjection μ t) := by
  rw [clock_price_min hd hs ht]
  refine Finset.sum_nonneg (fun i _ => add_nonneg (div_nonneg ?_
    (clockVar_pos hd hs ht i).le) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  rw [clock_half_identity hd]
  exact add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (hs.diag_nonneg i))
      (sub_nonneg.mpr (thermalFactor_le_sq hd t ht.le)))
    (mul_nonneg (mul_nonneg (by norm_num) (thermalFactor_pos d t).le)
      (hs.diffusivity_nonneg hd i))

theorem clock_speed_transfer (hd : 2 ≤ d) (hs : Standard μ) (hr : Standard ρ)
    (ht : 0 < t) (hm : ∀ i, diagonal ρ i = diagonal μ i) (i : Fin d) :
    clockCoordSpeed hd hr i t = clockCoordSpeed hd hs i t := by
  have hp : prescribed ρ = prescribed μ := by
    funext t j
    rw [prescribed,prescribed,diffusivity,diffusivity,hm]
  rw [clockCoordSpeed_explicit hd hr i ht,clockCoordSpeed_explicit hd hs i ht]
  simp only [clockSpeedSq,clockEnergy,clockAxisJ,clockRootD,clockRoot,hp,hm]

theorem chord_price_transfer (hd : 2 ≤ d) (hs : Standard μ) (hr : Standard ρ)
    (ht : 0 < t) (hm : ∀ i, diagonal ρ i = diagonal μ i) (δ β : ℝ) :
    clockPrice hd hr t (chordInfo ρ δ β t) (clockProjection ρ t) =
      clockPrice hd hs t (chordInfo μ δ β t) (clockProjection μ t) := by
  rw [clock_price_min hd hr ht,clock_price_min hd hs ht]
  simp only [chordInfo,Chord.meanWidth,Chord.offset,diffusivity,clockVarHalf,clockVar,clockTemp,
    clock_speed_transfer hd hs hr ht hm,hm]

#print axioms clock_price_nonneg
#print axioms clock_speed_transfer
#print axioms chord_price_transfer

end
end Landau.Sharp
