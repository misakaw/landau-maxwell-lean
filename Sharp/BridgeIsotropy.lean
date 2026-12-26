module
public import Sharp.SpectralSign
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Landau.Velocity.Walk Landau.Dynamics
open scoped NNReal

variable {q : ℕ} {g : ℝ → ℝ → ℝ}

theorem euclidean_radius (x : Space q) : ‖WithLp.toLp 2 x‖^2 = r2 x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [r2, Real.norm_eq_abs]

theorem bridge_isotropic (g : ℝ → ℝ → ℝ) {x y : Space q} (h : r2 x = r2 y) (a : ℝ) :
    bridgeFunctional g x a = bridgeFunctional g y a := by
  let e := MeasurableEquiv.toLp 2 (Space q)
  let R := (ℝ ∙ (e x - e y))ᗮ.reflection
  have hn : ‖e x‖ = ‖e y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (euclidean_radius x).trans (h.trans (euclidean_radius y).symm)
  have hx : R (e x) = e y := Submodule.reflection_sub hn
  let S := e.trans (R.toMeasurableEquiv.trans e.symm)
  have hm : MeasurePreserving e.symm :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin q)
  have hs : MeasurePreserving S := (hm.comp R.measurePreserving).comp hm.symm
  have he (z : Space q) : e (S z) = R (e z) := by
    change e (e.symm (R (e z))) = _
    exact e.apply_symm_apply _
  have hr (z : Space q) : r2 (S z) = r2 z := by
    rw [← euclidean_radius, ← euclidean_radius]
    change ‖e (S z)‖^2 = ‖e z‖^2
    rw [he, R.norm_map]
  have ha (z : Space q) : S (z + a • x) = S z + a • y := by
    apply e.injective
    have hadd (u v : Space q) : e (u + a • v) = e u + a • e v := by
      exact (WithLp.toLp_add 2 _ _).trans
        (congrArg (e u + ·) (WithLp.toLp_smul 2 a v))
    rw [he, hadd, hadd, he, map_add, map_smul, hx]
  unfold bridgeFunctional
  rw [← hs.integral_comp' (bridgeTerm g y a)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [bridgeTerm, gauss, ← ha, hr]

theorem scaled_radius (x : Space q) (b : ℝ) : r2 (b • x) = b^2 * r2 x := by
  simp [r2, mul_pow, Finset.mul_sum]

theorem bridge_radial (hg : ∀ v : Space q, MonotoneOn (bridgeFunctional g v) (Ici 0))
    {x y : Space q} (h : r2 x ≤ r2 y) :
    bridgeFunctional g x 1 ≤ bridgeFunctional g y 1 := by
  rcases h.eq_or_lt with h | h
  · exact (bridge_isotropic g h 1).le
  have hy : 0 < r2 y := (r2_nonneg x).trans_lt h
  let b := Real.sqrt (r2 x / r2 y)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb' : b ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hy).2 h.le)
  have he : r2 x = r2 (b • y) := by
    rw [scaled_radius, Real.sq_sqrt (div_nonneg (r2_nonneg x) hy.le), div_mul_cancel₀ _ hy.ne']
  rw [bridge_isotropic g he]
  have hv : bridgeFunctional g (b • y) 1 = bridgeFunctional g y b := by
    simp only [bridgeFunctional, bridgeTerm, one_smul]
  rw [hv]
  exact hg y hb zero_le_one hb'


end
end Landau.Sharp
