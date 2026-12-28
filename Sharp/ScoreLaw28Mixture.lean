module
public import Sharp.ScoreLaw28
public import Sharp.Arc28Weak
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ScoreLaw28Mixture
open ScoreLaw28 AngleMix AngleLaw28 Arc

private lemma affineGaussianWave_integrable
    (L : Point2 ≃L[ℝ] Point2) (Y k : Point2) :
    Integrable (fun x : Point2 => (affineGaussianDensity L Y x : ℂ) *
      Complex.exp (Complex.I * (AngleLaw28.phase k x : ℂ))) := by
  have hρ : Integrable (affineGaussianDensity L Y) := by
    have hi := ScoreMom28.affineGaussianDensity_mul_integrable L Y (fun _ => 1)
      (by simpa using integrable_gauss (d := 2) zero_lt_one)
    simpa using hi
  have hm : Measurable (fun x : Point2 =>
      Complex.exp (Complex.I * (AngleLaw28.phase k x : ℂ))) := by
    exact Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (by
        unfold AngleLaw28.phase
        fun_prop)))
  have hb : ∀ᵐ x ∂volume,
      ‖Complex.exp (Complex.I * (AngleLaw28.phase k x : ℂ))‖ ≤ 1 :=
    Filter.Eventually.of_forall fun x => by
      rw [Complex.norm_exp]
      simp
  exact (hρ.ofReal.bdd_mul hm.aestronglyMeasurable hb).congr
    (Filter.Eventually.of_forall fun x => by
      dsimp
      exact mul_comm _ _)

private lemma finiteAffineGaussianDensity_coordinateCharFun
    {n : ℕ} (w : Fin n → ℝ) (L : Fin n → Point2 ≃L[ℝ] Point2)
    (Y : Fin n → Point2) (hw : ∀ i, 0 ≤ w i) (k : Point2) :
    coordinateCharFun (densityMeasure (finiteAffineGaussianDensity w L Y)) k =
      ∑ i, (w i : ℂ) *
        coordinateCharFun (densityMeasure (affineGaussianDensity (L i) (Y i))) k := by
  have hm : Measurable (finiteAffineGaussianDensity w L Y) :=
    (finiteAffineGaussianDensity_smooth w L Y).continuous.measurable
  have hnonneg (x : Point2) : 0 ≤ finiteAffineGaussianDensity w L Y x := by
    unfold finiteAffineGaussianDensity
    exact Finset.sum_nonneg fun i hi =>
      mul_nonneg (hw i) (affineGaussianDensity_pos (L i) (Y i) x).le
  rw [density_coordinateCharFun_eq_volume _ hm hnonneg]
  have hterm (i : Fin n) : Integrable (fun x : Point2 =>
      (w i : ℂ) * ((affineGaussianDensity (L i) (Y i) x : ℂ) *
        Complex.exp (Complex.I * (AngleLaw28.phase k x : ℂ)))) := by
    exact (affineGaussianWave_integrable (L i) (Y i) k).const_mul (w i : ℂ)
  calc
    (∫ x, (finiteAffineGaussianDensity w L Y x : ℂ) *
        Complex.exp (Complex.I * (AngleLaw28.phase k x : ℂ))) =
      ∫ x, ∑ i, (w i : ℂ) * ((affineGaussianDensity (L i) (Y i) x : ℂ) *
        Complex.exp (Complex.I * (AngleLaw28.phase k x : ℂ))) := by
          apply integral_congr_ae
          filter_upwards [] with x
          rw [finiteAffineGaussianDensity, Complex.ofReal_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hi
          rw [Complex.ofReal_mul]
          ring
    _ = ∑ i, ∫ x, (w i : ℂ) * ((affineGaussianDensity (L i) (Y i) x : ℂ) *
        Complex.exp (Complex.I * (AngleLaw28.phase k x : ℂ))) := by
          exact integral_finsetSum _ (fun i hi => hterm i)
    _ = ∑ i, (w i : ℂ) *
        coordinateCharFun (densityMeasure (affineGaussianDensity (L i) (Y i))) k := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [integral_const_mul]
          exact congrArg (fun c : ℂ => (w i : ℂ) * c)
            (density_coordinateCharFun_eq_volume
              (affineGaussianDensity (L i) (Y i))
              (affineGaussianDensity_smooth (L i) (Y i)).continuous.measurable
              (fun x => (affineGaussianDensity_pos (L i) (Y i) x).le) k).symm

theorem physicalMeasure_coordinateCharFun
    {x y : ℝ} {N : ℕ} (hx : x ∈ Ioc (0:ℝ) (3/25))
    (hy : y ∈ Icc (0:ℝ) (3/5)) (hN : 0 < N) (Z k : Point2) :
    coordinateCharFun (Arc.physicalMeasure N y x Z) k =
      AngleLaw28.noncentralPrefixFourier (Arc.rootQ x) (x*y) N N Z k := by
  classical
  let q := Arc.rootQ x
  have hp : Arc.Proper (Arc.weight N) (Arc.physicalP N y x) :=
    Arc.physical_proper hx hy hN
  have hrepresentation : Arc.physicalDensity N y x Z =
      finiteAffineGaussianDensity (Arc.weight N)
        (fun i => (Arc.physicalP N y x i).factor) (Arc.physicalY N x Z) := by
    exact hp.affine (Arc.physicalY N x Z)
  rw [Arc.physicalMeasure, hrepresentation]
  rw [finiteAffineGaussianDensity_coordinateCharFun
    (Arc.weight N) (fun i => (Arc.physicalP N y x i).factor)
    (Arc.physicalY N x Z) hp.nonneg k]
  have hcomponent (i : Fin (Arc.count N)) :
      coordinateCharFun
          (densityMeasure (affineGaussianDensity (Arc.physicalP N y x i).factor
            (Arc.physicalY N x Z i))) k =
        AngleLaw28.noncentralPathFourier q (x*y) N N (Arc.signsAt N i) Z k := by
    have hcov : Arc.physicalP N y x i =
        Arc.mat (1-(Arc.clock q N N)^2) (x*y)
          (Arc.track q N N (Arc.signsAt N i)) := by
      simp [Arc.physicalP, Arc.spread, Arc.sample, Arc.terminal, q,
        Arc.clock_end q hN, Arc.rootQ_sq hx.2]
    have hmean : Arc.physicalY N x Z i =
        AngleLaw28.noncentralMean Z (Arc.track q N N (Arc.signsAt N i)) := by
      simp [Arc.physicalY, Arc.sample, Arc.terminal, AngleLaw28.noncentralMean, q]
    have hdens : affineGaussianDensity (Arc.physicalP N y x i).factor
        (Arc.physicalY N x Z i) =
        (Arc.physicalP N y x i).normal (Arc.physicalY N x Z i) := by
      funext X
      exact (hp.pos i).density_eq (Arc.physicalY N x Z i) X
    rw [hdens]
    rw [ScoreLaw28.Pos.normal_coordinateCharFun (hp.pos i)
      (Arc.physicalY N x Z i) k]
    rw [AngleLaw28.noncentralPathFourier, hmean, Arc.kernelPathFourier,
      Arc.gaussianSymFactor, hcov]
  have hsum :
      (∑ i : Fin (Arc.count N), (Arc.weight N i : ℂ) *
        AngleLaw28.noncentralPathFourier q (x*y) N N (Arc.signsAt N i) Z k) =
        AngleLaw28.noncentralPrefixFourier q (x*y) N N Z k := by
    unfold AngleLaw28.noncentralPrefixFourier patternMean
    unfold Arc.weight Arc.count Arc.signsAt
    rw [← Finset.mul_sum]
    have hs :
        (∑ i : Fin (Fintype.card (BoolPattern N)),
          AngleLaw28.noncentralPathFourier q (x*y) N N
            ((Fintype.equivFin (BoolPattern N)).symm i) Z k) =
          ∑ σ : BoolPattern N,
            AngleLaw28.noncentralPathFourier q (x*y) N N σ Z k := by
      exact Fintype.sum_equiv ((Fintype.equivFin (BoolPattern N)).symm)
        (fun i => AngleLaw28.noncentralPathFourier q (x*y) N N
          ((Fintype.equivFin (BoolPattern N)).symm i) Z k)
        (fun σ => AngleLaw28.noncentralPathFourier q (x*y) N N σ Z k)
        (fun _ => rfl)
    rw [hs]
    congr 1
    have hc : (Fintype.card (BoolPattern N) : ℂ) =
        ((Fintype.card (BoolPattern N) : ℝ) : ℂ) := by norm_cast
    rw [hc, ← Complex.ofReal_inv]
  calc
    (∑ i : Fin (Arc.count N), (Arc.weight N i : ℂ) *
        coordinateCharFun (densityMeasure
          (affineGaussianDensity (Arc.physicalP N y x i).factor
            (Arc.physicalY N x Z i))) k) =
      ∑ i : Fin (Arc.count N), (Arc.weight N i : ℂ) *
        AngleLaw28.noncentralPathFourier q (x*y) N N (Arc.signsAt N i) Z k := by
          apply Finset.sum_congr rfl
          intro i hi
          exact congrArg (fun c : ℂ => (Arc.weight N i : ℂ) * c) (hcomponent i)
    _ = AngleLaw28.noncentralPrefixFourier q (x*y) N N Z k := hsum

end ScoreLaw28Mixture
end
end Landau.Sharp
