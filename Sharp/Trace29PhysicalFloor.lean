module
public import Sharp.Trace29PrecisionCap
public import Sharp.Vista29Widths

@[expose] public section
namespace Landau.Sharp.Trace29

open scoped BigOperators MatrixOrder
open Landau.Sharp

/-- A single physical step has at least the hot-axis variance in every
coordinate, provided the cold perturbation respects its simplex lower bound. -/
theorem physical_step_variance_floor {d : ℕ} (k : Fin d)
    (w l δ j θ : ℝ) (a : Fin d → ℝ) (b : Fin d)
    (hl : 0 ≤ l) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 10)
    (hj0 : 0 ≤ j) (hj1 : j ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ha : -(1-j)*δ ≤ a b) :
    w - (1-δ)*l ≤ physicalStepVariance k w l δ j θ a b := by
  by_cases hbk : b = k
  · subst b
    simp [physicalStepVariance]
  · rw [physicalStepVariance, ite_eq_right hbk]
    have hcoeff : 0 ≤ (1-δ)*(1+j) + θ*a b := by
      have hta : -(1-j)*δ ≤ θ*a b := by
        by_cases hneg : a b < 0
        · have hmul : a b ≤ θ*a b := by
            have hp : 0 ≤ (1-θ) * (-(a b)) :=
              mul_nonneg (by linarith) (neg_nonneg.mpr hneg.le)
            nlinarith [hp]
          linarith
        · have ha0 : 0 ≤ a b := le_of_not_gt hneg
          have hmul : 0 ≤ θ*a b := mul_nonneg hθ0 ha0
          nlinarith [hδ0, hj0, hj1]
      nlinarith [hδ1]
    have hmul := mul_nonneg hl hcoeff
    nlinarith

/-- Summing the stepwise covariance floors removes the rotations. -/
theorem physical_path_covariance_floor {d : ℕ} {ι : Type*} [Fintype ι]
    (O : ι → Mat d) (k : Fin d) (w l : ι → ℝ)
    (δ j θ : ℝ) (a : Fin d → ℝ) (y D : ℝ)
    (hO : ∀ i, O i * Matrix.transpose (O i) = (1 : Mat d))
    (hw : ∑ i, w i = y) (hl : ∑ i, l i = D)
    (hstep : ∀ i b,
      w i - (1-δ)*l i ≤ physicalStepVariance k (w i) (l i) δ j θ a b) :
    (y-(1-δ)*D) • (1 : Mat d) ≤
      rotatedFamily O (fun i b => physicalStepVariance k (w i) (l i) δ j θ a b) := by
  have h := rotatedFamily_ge_component_floor O
    (fun i b => physicalStepVariance k (w i) (l i) δ j θ a b)
    (fun i => w i - (1-δ)*l i) hO
    hstep
  have hsum : (∑ i, (w i-(1-δ)*l i)) = y-(1-δ)*D := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw, hl]
  simpa [hsum] using h

/-- The physical path covariance has the band-clock floor. -/
theorem physical_path_band_floor {d : ℕ} {ι : Type*} [Fintype ι]
    (O : ι → Mat d) (k : Fin d) (w l : ι → ℝ)
    (δ j θ : ℝ) (a : Fin d → ℝ) (t : ℝ)
    (hO : ∀ i, O i * Matrix.transpose (O i) = (1 : Mat d))
    (hw : ∑ i, w i = Landau.Sharp.scale t)
    (hl : ∑ i, l i = Chord.driftWidth d t)
    (hstep : ∀ i b,
      w i - (1-δ)*l i ≤ physicalStepVariance k (w i) (l i) δ j θ a b) :
    bandClock d δ t • (1 : Mat d) ≤
      rotatedFamily O (fun i b => physicalStepVariance k (w i) (l i) δ j θ a b) := by
  have h := physical_path_covariance_floor O k w l δ j θ a
    (Landau.Sharp.scale t) (Chord.driftWidth d t) hO hw hl hstep
  have heq : Landau.Sharp.scale t - (1-δ)*Chord.driftWidth d t = bandClock d δ t := by
    simp only [bandClock, Chord.driftWidth, Landau.Sharp.scale, fisherClock]
    ring
  rw [← heq]
  exact h

end Landau.Sharp.Trace29
end
