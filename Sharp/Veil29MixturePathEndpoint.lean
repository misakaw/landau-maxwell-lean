module
public import Sharp.Veil29IntervalCauchy
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Set Topology
open Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

def scaleMixtureRootScorePath {n : ℕ} (weight σ τ : Fin n → ℝ)
    (x : Space 1) (q : ℝ) : ℝ :=
  Real.sqrt (scaleMixtureDensity weight σ τ q x) *
    (scaleMixtureScore weight σ τ q x - scaleMixtureScore weight σ τ 1 x)

def scaleMixtureRootScoreSlope {n : ℕ} (weight σ τ : Fin n → ℝ)
    (x : Space 1) (q : ℝ) : ℝ :=
  Real.sqrt (scaleMixtureDensity weight σ τ q x) *
    (AngleMix.posterior weight
        (fun i X => gauss (d := 1) (scalePath σ τ q i ^ 2) X)
        (fun i X => 2 * X 0 * (τ i - σ i) / (scalePath σ τ q i)^3) x +
      AngleMix.posterior weight
        (fun i X => gauss (d := 1) (scalePath σ τ q i ^ 2) X)
        (fun i X => (τ i - σ i) / scalePath σ τ q i *
          ((X 0 / scalePath σ τ q i)^2 - 1) *
          (-(X 0) / scalePath σ τ q i ^ 2)) x -
      AngleMix.posterior weight
        (fun i X => gauss (d := 1) (scalePath σ τ q i ^ 2) X)
        (fun i X => (τ i - σ i) / scalePath σ τ q i *
          ((X 0 / scalePath σ τ q i)^2 - 1)) x *
      (scaleMixtureScore weight σ τ q x +
        scaleMixtureScore weight σ τ 1 x) / 2)

theorem scaleMixtureRootScorePath_hasDerivAt
    {n : ℕ} (weight σ τ : Fin n → ℝ) (x : Space 1) (q : ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hsum : ∑ i, weight i = 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hσ : ∀ i, 0 < σ i) (hτ : ∀ i, 0 < τ i) :
    HasDerivAt (scaleMixtureRootScorePath weight σ τ x)
      (scaleMixtureRootScoreSlope weight σ τ x q) q := by
  change HasDerivAt
    (fun u => Real.sqrt (scaleMixtureDensity weight σ τ u x) *
      (scaleMixtureScore weight σ τ u x - scaleMixtureScore weight σ τ 1 x))
    (scaleMixtureRootScoreSlope weight σ τ x q) q
  exact scaleMixture_root_score_deriv_simplified weight σ τ q x hw hsum
    hq0 hq1 hσ hτ

/-- The explicit derivative is continuous on the physical interpolation
interval, because all component scales and mixture densities stay positive. -/
theorem scaleMixtureRootScoreSlope_continuousOn
    {n : ℕ} (weight σ τ : Fin n → ℝ) (x : Space 1)
    (hw : ∀ i, 0 ≤ weight i) (hsum : ∑ i, weight i = 1)
    (hσ : ∀ i, 0 < σ i) (hτ : ∀ i, 0 < τ i) :
    ContinuousOn (scaleMixtureRootScoreSlope weight σ τ x) (Icc 0 1) := by
  have hden : ∀ q ∈ Icc (0:ℝ) 1, 0 < scaleMixtureDensity weight σ τ q x := by
    intro q hq
    exact scaleMixtureDensity_pos weight σ τ q x hw hsum hq.1 hq.2 hσ hτ
  have hscale : ∀ q ∈ Icc (0:ℝ) 1, ∀ i, 0 < scalePath σ τ q i := by
    intro q hq i
    exact scalePath_pos σ τ q i hq.1 hq.2 (hσ i) (hτ i)
  have hscaleCont : ∀ i, ContinuousOn (fun q => scalePath σ τ q i) (Icc (0:ℝ) 1) := by
    intro i
    unfold scalePath
    fun_prop
  have hgauss : ∀ i, ContinuousOn
      (fun q => gauss (d := 1) (scalePath σ τ q i ^ 2) x) (Icc (0:ℝ) 1) := by
    intro i
    have hvar : ContinuousOn (fun q => scalePath σ τ q i ^ 2) (Icc (0:ℝ) 1) :=
      (hscaleCont i).pow 2
    have harg : ContinuousOn (fun q => Real.pi * (2 * scalePath σ τ q i ^ 2))
        (Icc (0:ℝ) 1) := by fun_prop
    have hroot : ContinuousOn
        (fun q => Real.sqrt (Real.pi * (2 * scalePath σ τ q i ^ 2)))
        (Icc (0:ℝ) 1) := Real.continuous_sqrt.continuousOn.comp harg
          (fun _ _ => Set.mem_univ _)
    have hrootne : ∀ q ∈ Icc (0:ℝ) 1,
        Real.sqrt (Real.pi * (2 * scalePath σ τ q i ^ 2)) ≠ 0 := by
      intro q hq
      have hp := hscale q hq i
      positivity
    have hdenom : ∀ q ∈ Icc (0:ℝ) 1,
        2 * scalePath σ τ q i ^ 2 ≠ 0 := by
      intro q hq
      have hp := hscale q hq i
      positivity
    have hexpArg : ContinuousOn (fun q => -(r2 x) / (2 * scalePath σ τ q i ^ 2))
        (Icc (0:ℝ) 1) := by
      exact continuousOn_const.div (continuousOn_const.mul hvar) hdenom
    have hexp : ContinuousOn (fun q => Real.exp (-(r2 x) / (2 * scalePath σ τ q i ^ 2)))
        (Icc (0:ℝ) 1) := Real.continuous_exp.continuousOn.comp hexpArg
          (fun _ _ => Set.mem_univ _)
    unfold Landau.Velocity.gauss
    exact (hroot.inv₀ hrootne).pow 1 |>.mul hexp
  have hdensity : ContinuousOn (scaleMixtureDensity weight σ τ · x)
      (Icc (0:ℝ) 1) := by
    unfold scaleMixtureDensity AngleMix.density
    change ContinuousOn (fun q => ∑ i, weight i *
      gauss (d := 1) (scalePath σ τ q i ^ 2) x) (Icc (0:ℝ) 1)
    exact continuousOn_finsetSum Finset.univ fun i hi =>
      continuousOn_const.mul (hgauss i)
  have hpathne : ∀ i q, q ∈ Icc (0:ℝ) 1 → scalePath σ τ q i ≠ 0 := by
    intro i q hq
    exact (hscale q hq i).ne'
  have hpost : ∀ (f : Fin n → ℝ → ℝ),
      (∀ i, ContinuousOn (f i) (Icc (0:ℝ) 1)) →
      ContinuousOn (fun q => AngleMix.posterior weight
        (fun i X => gauss (d := 1) (scalePath σ τ q i ^ 2) X)
        (fun i X => f i q) x) (Icc (0:ℝ) 1) := by
    intro f hf
    unfold AngleMix.posterior AngleMix.numerator
    apply ContinuousOn.div
    · exact continuousOn_finsetSum Finset.univ fun i hi =>
        (continuousOn_const.mul (hgauss i)).mul (hf i)
    · simpa [scaleMixtureDensity, AngleMix.density] using hdensity
    · intro q hq
      exact (hden q hq).ne'
  let fscore : Fin n → ℝ → ℝ := fun i q => -(x 0) / scalePath σ τ q i ^ 2
  let ft : Fin n → ℝ → ℝ := fun i q =>
    (τ i - σ i) / scalePath σ τ q i * ((x 0 / scalePath σ τ q i)^2 - 1)
  let ftdot : Fin n → ℝ → ℝ := fun i q =>
    2 * (x 0) * (τ i - σ i) / (scalePath σ τ q i)^3
  have hfscore : ∀ i, ContinuousOn (fscore i) (Icc (0:ℝ) 1) := by
    intro i
    dsimp [fscore]
    exact continuousOn_const.div ((hscaleCont i).pow 2) (fun q hq =>
      pow_ne_zero 2 (hpathne i q hq))
  have hft : ∀ i, ContinuousOn (ft i) (Icc (0:ℝ) 1) := by
    intro i
    dsimp [ft]
    have hr : ContinuousOn (fun q => (τ i - σ i) / scalePath σ τ q i)
        (Icc (0:ℝ) 1) :=
      continuousOn_const.div (hscaleCont i) (hpathne i)
    have hxr : ContinuousOn (fun q => (x 0) / scalePath σ τ q i)
        (Icc (0:ℝ) 1) := continuousOn_const.div (hscaleCont i) (hpathne i)
    exact hr.mul ((hxr.pow 2).sub continuousOn_const)
  have hftdot : ∀ i, ContinuousOn (ftdot i) (Icc (0:ℝ) 1) := by
    intro i
    dsimp [ftdot]
    have hdenom : ContinuousOn (fun q => (scalePath σ τ q i)^3) (Icc (0:ℝ) 1) :=
      (hscaleCont i).pow 3
    exact continuousOn_const.div hdenom (fun q hq =>
      pow_ne_zero 3 (hpathne i q hq))
  have hpostScore := hpost fscore hfscore
  have hpostT := hpost ft hft
  have hpostTScore := hpost (fun i q => ft i q * fscore i q)
    (fun i => (hft i).mul (hfscore i))
  have hpostDot := hpost ftdot hftdot
  have hEnd : ContinuousOn (fun _ : ℝ => scaleMixtureScore weight σ τ 1 x)
      (Icc (0:ℝ) 1) := continuousOn_const
  have hsqrt : ContinuousOn (fun q => Real.sqrt (scaleMixtureDensity weight σ τ q x))
      (Icc (0:ℝ) 1) := Real.continuous_sqrt.continuousOn.comp hdensity
        (fun q hq => Set.mem_univ _)
  change ContinuousOn (fun q => Real.sqrt (scaleMixtureDensity weight σ τ q x) *
    (AngleMix.posterior weight
        (fun i X => gauss (d := 1) (scalePath σ τ q i ^ 2) X)
        (fun i X => ftdot i q) x +
      AngleMix.posterior weight
        (fun i X => gauss (d := 1) (scalePath σ τ q i ^ 2) X)
        (fun i X => ft i q * fscore i q) x -
      AngleMix.posterior weight
        (fun i X => gauss (d := 1) (scalePath σ τ q i ^ 2) X)
        (fun i X => ft i q) x *
      (AngleMix.posterior weight
          (fun i X => gauss (d := 1) (scalePath σ τ q i ^ 2) X)
          (fun i X => fscore i q) x +
        scaleMixtureScore weight σ τ 1 x) / 2)) (Icc (0:ℝ) 1)
  have hterm : ContinuousOn (fun q =>
      AngleMix.posterior weight
          (fun i X => gauss (d := 1) (scalePath σ τ q i ^ 2) X)
          (fun i X => ft i q) x *
        (AngleMix.posterior weight
            (fun i X => gauss (d := 1) (scalePath σ τ q i ^ 2) X)
            (fun i X => fscore i q) x +
          scaleMixtureScore weight σ τ 1 x) / 2) (Icc (0:ℝ) 1) := by
    have hp := hpostT.mul (hpostScore.add hEnd)
    exact hp.div_const 2
  exact hsqrt.mul ((hpostDot.add hpostTScore).sub hterm)

/-- Pointwise endpoint score discrepancy controlled by the pathwise
derivative energy. -/
theorem scaleMixture_root_score_endpoint_sq_le
    {n : ℕ} (weight σ τ : Fin n → ℝ) (x : Space 1)
    (hw : ∀ i, 0 ≤ weight i) (hsum : ∑ i, weight i = 1)
    (hσ : ∀ i, 0 < σ i) (hτ : ∀ i, 0 < τ i) :
    (scaleMixtureRootScorePath weight σ τ x 0)^2 ≤
      ∫ q in (0:ℝ)..1, (scaleMixtureRootScoreSlope weight σ τ x q)^2 := by
  have hcont := scaleMixtureRootScoreSlope_continuousOn weight σ τ x hw hsum hσ hτ
  have hderiv : ∀ q ∈ Icc (0:ℝ) 1,
      HasDerivAt (scaleMixtureRootScorePath weight σ τ x)
        (scaleMixtureRootScoreSlope weight σ τ x q) q := by
    intro q hq
    exact scaleMixtureRootScorePath_hasDerivAt weight σ τ x q hw hsum hq.1 hq.2 hσ hτ
  have hend : scaleMixtureRootScorePath weight σ τ x 1 = 0 := by
    simp [scaleMixtureRootScorePath]
  have hbase := interval_endpoint_sq_le_deriv_integral
    (scaleMixtureRootScorePath weight σ τ x)
    (scaleMixtureRootScoreSlope weight σ τ x) hcont hderiv hend
  exact hbase

end Veil29
end
end Landau.Sharp
