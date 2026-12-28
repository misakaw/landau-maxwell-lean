module
public import Sharp.ChordEnvelopes
public import Sharp.ClockEnergy
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Speed

variable {δ L x : ℝ}

theorem heat_denominator (μ : Measure (Space d)) (t : ℝ)
    (i : Fin d) : thermalFactor d t * (diffusivity μ i + relaxationRate d*t) ≤
      prescribed μ t i := by
  unfold prescribed
  linarith only [Chord.thermal_exp d t]

theorem heat_square (hd : 2 ≤ d) (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (i : Fin d) (hi : diffusivity μ i = δ) :
    (1-prescribed μ t i)^2 * (δ+relaxationRate d*t) ≤ prescribed μ t i := by
  have hp := thermalFactor_pos d t
  have hL := relaxationRate_pos hd
  have he : 0 ≤ 1-prescribed μ t i := by
    rw [prescribed,hi]
    linarith only [mul_nonneg hp.le (sub_nonneg.mpr hδ')]
  have hu : 1-prescribed μ t i ≤ thermalFactor d t := by
    rw [prescribed,hi]
    linarith only [mul_nonneg hp.le hδ]
  have hs := (mul_le_mul_of_nonneg_left (hu.trans (thermalFactor_le hd ht)) he)
  rw [mul_one,← sq] at hs
  have hi' := heat_denominator μ t i
  rw [hi] at hi'
  exact (mul_le_mul_of_nonneg_right (hs.trans hu)
    (add_nonneg hδ (mul_nonneg hL.le ht))).trans hi'

theorem root_fraction (hL : 0 < L) (ht : 0 < t) (hδ : 0 ≤ δ)
    (hx : x ∈ Icc (0:ℝ) 1) {M : ℝ} (hm : 0 < M)
    (he : (1-M)^2 * (δ+L*(t*x)) ≤ M) :
    2*t*((L*x)^2/4*((1-M)^2/M)) ≤
      L*x/2*(L*t/(δ+L*t)) := by
  have hp := hx.1
  have h : (1-M)^2 * (x*(δ+L*t)) ≤ M := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) he
    linarith only [mul_le_of_le_one_left hδ hx.2]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h hp]

theorem hot_factor (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (hx : x ∈ Icc (0:ℝ) 1) {i : Fin d} (hi : diffusivity μ i = δ) (hδ : δ ≤ 1) :
    2*t*(clockRootD μ i t x)^2 ≤
      relaxationRate d * x/2*(relaxationRate d*t/(δ+relaxationRate d*t)) := by
  rcases hx.1.eq_or_lt with hz|hp
  · simp [← hz,clockRootD]
  have hm := prescribed_strict hd hs (mul_pos ht hp) i
  have hδ' : 0 ≤ δ := hi ▸ hs.diffusivity_nonneg hd i
  rw [clockRootD_square hd hs ht hp]
  exact root_fraction (relaxationRate_pos hd) ht hδ' hx hm
    (heat_square hd (mul_pos ht hp).le hδ' hδ i hi)

#print axioms hot_factor

end Speed

end
end Landau.Sharp
