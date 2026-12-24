module

public import Landau.VelocitySlice
public import Landau.HighDim

@[expose] public section

namespace Landau.Velocity

open MeasureTheory Angular Coordinate Landau.High

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace Regular

variable {d : ℕ} {u : Space d → ℝ}
  [IsProbabilityMeasure (law u)] (h : Regular u)
include h

omit h [IsProbabilityMeasure (law u)] in
lemma high_defect_eq_production :
    normalizedDefect (highCoordinateX (diffusion u) (info u))
        (Rotation.vMean u / ((d : ℝ) - 1)) =
      production u (diffusion u) ((d : ℝ) - 1) := by
  have hxsum :
      (∑ i : Fin d, (diffusion u i * info u i - 1)) =
        (∑ i : Fin d, diffusion u i * info u i) - (d : ℝ) := by
    simp_rw [Finset.sum_sub_distrib]
    simp
  unfold normalizedDefect highCoordinateX production fisher
  rw [hxsum]
  ring

private theorem high_close_from_density (hd : 3 ≤ d)
    (ht : (∑ i : Fin d, temp u i) = (d : ℝ)) :
    phi u (diffusion u) ((d : ℝ) - 1) +
        2 * production u (diffusion u) ((d : ℝ) - 1) ≤
      -((production u (diffusion u) ((d : ℝ) - 1)) ^ 2 /
          (64 * (d : ℝ))) -
        (hotMass (diffusion u) /
          (1 - hotMass (diffusion u))) ^ 2 / 128 := by
  have hd₂ : 2 ≤ d := by omega
  have hdef := high_defect_eq_production (u := u)
  have hten := h.ten_of_density hd ht
  dsimp only at hten
  rw [← hdef] at hten
  have h10 :
      phi u (diffusion u) ((d : ℝ) - 1) +
          2 * normalizedDefect
            (highCoordinateX (diffusion u) (info u))
            (Rotation.vMean u / ((d : ℝ) - 1)) +
          (angularCoeff d / 8) *
            (Rotation.vMean u / ((d : ℝ) - 1)) ^ 2 ≤
        -2 * xSquareSum (highCoordinateX (diffusion u) (info u)) +
          (4 * (d : ℝ) / qDim d) * highZ (diffusion u) (info u) +
          (9 / (16 * qDim d)) * highPairTotal (diffusion u) (info u) +
          highRemainder (diffusion u) := by
    have hqeq : qDim d = (d : ℝ) - 1 := rfl
    have hkeq : angularCoeff d = Coordinate.k ((d : ℝ) - 1) := by
      simp [angularCoeff, qDim, Coordinate.k]
    have hzeq : highZ (diffusion u) (info u) =
        ∑ i : Fin d, ((1 - diffusion u i) / diffusion u i) *
          (diffusion u i * info u i) := rfl
    have hcoeff : (4 * (d : ℝ)) / qDim d =
        4 * ((d : ℝ) / qDim d) := by ring
    have hremeq : highRemainder (diffusion u) =
        ((d : ℝ) * Coordinate.imbalance (diffusion u)) ^ 2 /
          (56 * ((d : ℝ) - 1) ^ 2 *
            Coordinate.k ((d : ℝ) - 1)) := by
      simp only [highRemainder, highAnisotropy, hqeq, hkeq,
        Coordinate.imbalance]
    convert hten using 1
    · rw [hkeq]
    · rw [hremeq, hzeq, hcoeff]
      rfl
  have htemp : ∀ i, temp u i = (d : ℝ) - qDim d * diffusion u i := by
    intro i
    simpa [qDim] using temp_eq hd₂ u i
  have hclose := section4_estimate hd (temp u) (diffusion u) (info u)
    (Rotation.vMean u / ((d : ℝ) - 1))
    (phi u (diffusion u) ((d : ℝ) - 1))
    (fun i => h.diffusion_pos hd₂ ht i)
    (diffusion_sum hd₂ ht)
    (fun i => h.temp_pos i)
    htemp
    (fun i => h.info_lower i)
    h10
  have hdef' : normalizedDefect
      (highCoordinateX (diffusion u) (info u))
      (Rotation.vMean u / ((d : ℝ) - 1)) =
      production u (diffusion u) ((d : ℝ) - 1) := hdef
  rw [hdef'] at hclose
  exact hclose

theorem high_static_rho (hd : 3 ≤ d)
    (ht : (∑ i : Fin d, temp u i) = (d : ℝ)) :
    phi u (diffusion u) ((d : ℝ) - 1) +
        2 * production u (diffusion u) ((d : ℝ) - 1) +
        2 * (production u (diffusion u) ((d : ℝ) - 1)) ^ 2 /
          (128 * (d : ℝ)) ≤
      -(hotMass (diffusion u) /
          (1 - hotMass (diffusion u))) ^ 2 / 128 := by
  have hclose := high_close_from_density (u := u) h hd ht
  calc
    phi u (diffusion u) ((d : ℝ) - 1) +
        2 * production u (diffusion u) ((d : ℝ) - 1) +
        2 * (production u (diffusion u) ((d : ℝ) - 1)) ^ 2 /
          (128 * (d : ℝ)) =
      phi u (diffusion u) ((d : ℝ) - 1) +
        2 * production u (diffusion u) ((d : ℝ) - 1) +
        (production u (diffusion u) ((d : ℝ) - 1)) ^ 2 /
          (64 * (d : ℝ)) := by ring
    _ ≤ -(hotMass (diffusion u) /
          (1 - hotMass (diffusion u))) ^ 2 / 128 := by
      linarith [hclose]

theorem high_static (hd : 3 ≤ d)
    (ht : (∑ i : Fin d, temp u i) = (d : ℝ)) :
    phi u (diffusion u) ((d : ℝ) - 1) +
        2 * production u (diffusion u) ((d : ℝ) - 1) +
        2 * (production u (diffusion u) ((d : ℝ) - 1)) ^ 2 /
          (128 * (d : ℝ)) ≤ 0 := by
  have h := high_static_rho (u := u) h hd ht
  have hn : 0 ≤ (hotMass (diffusion u) /
      (1 - hotMass (diffusion u))) ^ 2 / 128 := by positivity
  linarith

end Regular

end
end Landau.Velocity
