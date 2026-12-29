module
public import Sharp.Trace29PhysicalFloor

@[expose] public section
namespace Landau.Sharp.Trace29

open Set
open scoped BigOperators MatrixOrder
open Landau.Sharp

/-- The full physical path covariance has the explicit `39/40` lower
eigenvalue on the short time strip. -/
theorem physical_path_precision_floor {d : ℕ} {ι : Type*} [Fintype ι]
    (O : ι → Mat d) (k : Fin d) (w l : ι → ℝ)
    (δ j θ : ℝ) (a : Fin d → ℝ) (t : ℝ)
    (hd : 4 ≤ d) (ht : 0 < t) (hy : scale t ≤ 1 / 10)
    (hδ : δ ∈ Icc (0 : ℝ) (scale t))
    (hj0 : 0 ≤ j) (hj1 : j ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hO : ∀ i, O i * Matrix.transpose (O i) = (1 : Mat d))
    (hw : ∑ i, w i = scale t)
    (hl : ∑ i, l i = Chord.driftWidth d t)
    (hl0 : ∀ i, 0 ≤ l i)
    (ha : ∀ b, -(1-j)*δ ≤ a b) :
    ((39 / 40 : ℝ) * (1 + Landau.Sharp.Dual.SplitHeat.BeamModel.beta d) * scale t ^ 2) • (1 : Mat d) ≤
      rotatedFamily O (fun i b => physicalStepVariance k (w i) (l i) δ j θ a b) := by
  have hstep : ∀ i b,
      w i - (1-δ)*l i ≤ physicalStepVariance k (w i) (l i) δ j θ a b := by
    intro i b
    exact physical_step_variance_floor k (w i) (l i) δ j θ a b
      (hl0 i) hδ.1 (by linarith [hδ.2, hy]) hj0 hj1 hθ0 hθ1 (ha b)
  have hpath := physical_path_band_floor O k w l δ j θ a t
    hO hw hl hstep
  have hband := (Landau.Sharp.Vista.width_caps hd ht hy hδ.1).2
  have hscalar : (39 / 40 : ℝ) * (1 + Landau.Sharp.Dual.SplitHeat.BeamModel.beta d) * scale t ^ 2 ≤ bandClock d δ t := by
    have hyfac : (39 / 40 : ℝ) ≤ 1 - scale t / 4 := by linarith
    have hn : 0 ≤ 1 + Landau.Sharp.Dual.SplitHeat.BeamModel.beta d := by
      have hd' : 2 ≤ d := by omega
      exact (add_nonneg (by norm_num) (Landau.Sharp.Dual.SplitHeat.BeamModel.j_pos hd').le)
    have hprod := mul_le_mul_of_nonneg_left hyfac
      (mul_nonneg hn (sq_nonneg (scale t)))
    calc
      (39 / 40 : ℝ) * (1 + Landau.Sharp.Dual.SplitHeat.BeamModel.beta d) * scale t ^ 2 ≤
          (1 + Landau.Sharp.Dual.SplitHeat.BeamModel.beta d) * scale t ^ 2 * (1 - scale t / 4) := by
            nlinarith [hprod]
      _ ≤ bandClock d δ t := hband
  have hsmul : ((39 / 40 : ℝ) * (1 + Landau.Sharp.Dual.SplitHeat.BeamModel.beta d) * scale t ^ 2) • (1 : Mat d) ≤
      bandClock d δ t • (1 : Mat d) := by
    apply Matrix.le_iff.mpr
    rw [show bandClock d δ t • (1 : Mat d) -
        ((39 / 40 : ℝ) * (1 + Landau.Sharp.Dual.SplitHeat.BeamModel.beta d) * scale t ^ 2) • (1 : Mat d) =
        (bandClock d δ t - (39 / 40 : ℝ) * (1 + Landau.Sharp.Dual.SplitHeat.BeamModel.beta d) * scale t ^ 2) • (1 : Mat d) by module]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hscalar)
  exact hsmul.trans hpath

end Landau.Sharp.Trace29
end
