module
public import Sharp.Flex29UniformDomination
public import Sharp.Flex29Density
public import Sharp.Flex29Det
public import Mathlib.Analysis.Calculus.Deriv.Prod
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Filter
open scoped Matrix Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Flex
variable {d : ℕ}

/-- The infinitesimal diagonal chart `X ↦ (I+(u-u₀)M)X`. -/
def diagonalChartD (M : Space d) (u₀ u : ℝ) (X : Space d) : Space d :=
  fun k => (1 + (u-u₀)*M k) * X k

def diagonalJacobianD (M : Space d) (u₀ u : ℝ) : ℝ :=
  ∏ k, (1 + (u-u₀)*M k)

def chartDensityD {n : ℕ} (F : ℝ → Fin n → Space d → ℝ)
    (M : Space d) (u₀ u : ℝ) (i : Fin n) (X : Space d) : ℝ :=
  diagonalJacobianD M u₀ u * F u i (diagonalChartD M u₀ u X)

def chartScoreD {n : ℕ} (S : ℝ → Fin n → Space d → Space d)
    (M : Space d) (u₀ u : ℝ) (i : Fin n) (X : Space d) : Space d :=
  fun j => (1 + (u-u₀)*M j) * S u i (diagonalChartD M u₀ u X) j

def chartTestD {n : ℕ} (h : ℝ → Fin n → ℝ)
    (M : Space d) (u₀ u : ℝ) (j : Fin d) (i : Fin n) : ℝ :=
  h u i / (1 + (u-u₀)*M j)

def correctedSpeedD {n : ℕ} (T : Fin n → Space d → ℝ)
    (S : Fin n → Space d → Space d) (M : Space d) (i : Fin n) (X : Space d) : ℝ :=
  T i X + ∑ k, M k * (1 - X k * S i X k)

def diagonalScaleD (M : Space d) (u₀ u : ℝ) (k : Fin d) : ℝ :=
  1 + (u-u₀)*M k

/-- The parameter score after changing coordinates by the centered diagonal chart. -/
def chartVelocityScoreD {n : ℕ} (T : ℝ → Fin n → Space d → ℝ)
    (S : ℝ → Fin n → Space d → Space d) (M : Space d) (u₀ u : ℝ)
    (i : Fin n) (X : Space d) : ℝ :=
  T u i (diagonalChartD M u₀ u X) +
    ∑ k, (M k / diagonalScaleD M u₀ u k -
      M k * X k * S u i (diagonalChartD M u₀ u X) k)

def coordinateTestVelocityD {n : ℕ} (a : Fin n → ℝ) (j : Fin d) (i : Fin n) : Space d :=
  fun k => if k = j then a i else 0

def chartTestVectorD {n : ℕ} (h : ℝ → Fin n → ℝ)
    (M : Space d) (u₀ u : ℝ) (j : Fin d) (i : Fin n) : Space d :=
  coordinateTestVelocityD (fun l => chartTestD h M u₀ u j l) j i

def chartTestSlopeD {n : ℕ} (hdot h : ℝ → Fin n → ℝ)
    (M : Space d) (u₀ u : ℝ) (j : Fin d) (i : Fin n) : ℝ :=
  hdot u i / (1 + (u-u₀)*M j) -
    h u i * M j / (1 + (u-u₀)*M j)^2

def chartTestVectorDotD {n : ℕ} (hdot : ℝ → Fin n → ℝ)
    (h : ℝ → Fin n → ℝ) (M : Space d) (u₀ u : ℝ)
    (j : Fin d) (i : Fin n) : Space d :=
  coordinateTestVelocityD (fun l => chartTestSlopeD hdot h M u₀ u j l) j i

def gaussianFamilyD {n : ℕ} (Q : ℝ → Fin n → (Mat d))
    (Y : ℝ → Fin n → Space d) (u : ℝ) (i : Fin n) (X : Space d) : ℝ :=
  Flex.normal (Q u i) (Y u i) X

def gaussianScoreFamilyD {n : ℕ} (Q : ℝ → Fin n → (Mat d))
    (Y : ℝ → Fin n → Space d) (u : ℝ) (i : Fin n) (X : Space d) : Space d :=
  Flex.score (Q u i) (Y u i) X

theorem diagonalChart3_base (M X : Space d) (u₀ : ℝ) :
    diagonalChartD M u₀ u₀ X = X := by
  ext k
  simp [diagonalChartD]

theorem diagonalJacobian3_base (M : Space d) (u₀ : ℝ) :
    diagonalJacobianD M u₀ u₀ = 1 := by
  simp [diagonalJacobianD]

theorem chartDensity3_base {n : ℕ} (F : ℝ → Fin n → Space d → ℝ)
    (M : Space d) (u₀ : ℝ) (i : Fin n) (X : Space d) :
    chartDensityD F M u₀ u₀ i X = F u₀ i X := by
  simp [chartDensityD, diagonalJacobian3_base, diagonalChart3_base]

private theorem diagonal_factor_hasDerivAt (m u₀ : ℝ) :
    HasDerivAt (fun u : ℝ => 1 + (u-u₀)*m) m u₀ := by
  have h := (hasDerivAt_id u₀).sub_const u₀
  have hp := h.mul_const m
  have hs := (hasDerivAt_const u₀ (1:ℝ)).add hp
  exact hs.congr_deriv (by ring)

theorem diagonalJacobian3_hasDerivAt (M : Space d) (u₀ : ℝ) :
    HasDerivAt (diagonalJacobianD M u₀) (∑ k, M k) u₀ := by
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun k u => 1+(u-u₀)*M k) (f' := M)
    (fun k _ => diagonal_factor_hasDerivAt (M k) u₀)
  exact h.congr_deriv (by simp)

/-- A first order joint parameter/spatial score identity.  This is the only
joint derivative input needed to compute the centered linear chart correction. -/
structure JointScoreJetD {n : ℕ} (F : ℝ → Fin n → Space d → ℝ)
    (S : Fin n → Space d → Space d) (T : Fin n → Space d → ℝ)
    (u₀ : ℝ) where
  L : Fin n → Space d → (ℝ × (Space d)) →L[ℝ] ℝ
  hasFDeriv : ∀ i X, HasFDerivAt (fun p : ℝ × (Space d) => F p.1 i p.2)
    (L i X) (u₀,X)
  formula : ∀ i X d,
    L i X d = F u₀ i X * (d.1*T i X - dotD d.2 (S i X))

theorem JointScoreJetD.chartDensity_hasDerivAt {n : ℕ}
    {F : ℝ → Fin n → Space d → ℝ} {S : Fin n → Space d → Space d}
    {T : Fin n → Space d → ℝ} {u₀ : ℝ}
    (hjet : JointScoreJetD F S T u₀) (M : Space d) (i : Fin n) (X : Space d) :
    HasDerivAt (fun u => chartDensityD F M u₀ u i X)
      (chartDensityD F M u₀ u₀ i X * correctedSpeedD T S M i X) u₀ := by
  let arg : ℝ → ℝ × (Space d) := fun u => (u, diagonalChartD M u₀ u X)
  have hcoord (k : Fin d) : HasDerivAt (fun u => diagonalChartD M u₀ u X k)
      (M k * X k) u₀ := by
    have h := diagonal_factor_hasDerivAt (M k) u₀
    simpa [diagonalChartD] using h.mul_const (X k)
  have hchart : HasDerivAt (fun u => diagonalChartD M u₀ u X)
      (fun k => M k * X k) u₀ := by
    apply hasDerivAt_pi.mpr
    exact hcoord
  have harg : HasDerivAt arg (1, fun k => M k * X k) u₀ := by
    dsimp [arg]
    exact (hasDerivAt_id u₀).prodMk hchart
  have harg0 : arg u₀ = (u₀, X) := by
    simp [arg, diagonalChart3_base]
  have hF : HasFDerivAt (fun p : ℝ × (Space d) => F p.1 i p.2) (hjet.L i X) (arg u₀) := by
    rw [harg0]
    exact hjet.hasFDeriv i X
  have hcompose := hF.comp_hasDerivAt u₀ harg
  have hcompose' : HasDerivAt (fun u => F u i (diagonalChartD M u₀ u X))
      (F u₀ i X * (T i X - dotD (fun k => M k * X k) (S i X))) u₀ := by
    have hv := hcompose.congr_deriv (hjet.formula i X (1, fun k => M k * X k))
    have hv' : HasDerivAt ((fun p : ℝ × (Space d) => F p.1 i p.2) ∘ arg)
        (F u₀ i X * (T i X - dotD (fun k => M k * X k) (S i X))) u₀ := by
      simpa [dotD] using hv
    have heq : (fun u => F (arg u).1 i (arg u).2) =
        fun u => F u i (diagonalChartD M u₀ u X) := by rfl
    exact hv'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => congrFun heq u)
  have hjac := diagonalJacobian3_hasDerivAt M u₀
  have hprod := hjac.mul hcompose'
  have hbase : diagonalJacobianD M u₀ u₀ = 1 := diagonalJacobian3_base M u₀
  have hchart0 : diagonalChartD M u₀ u₀ X = X := diagonalChart3_base M X u₀
  rw [hchart0] at hprod
  have hvalue : (∑ k, M k) * F u₀ i X +
      diagonalJacobianD M u₀ u₀ *
        (F u₀ i X * (T i X - dotD (fun k => M k * X k) (S i X))) =
      chartDensityD F M u₀ u₀ i X * correctedSpeedD T S M i X := by
    dsimp [chartDensityD,correctedSpeedD,dotD]
    rw [hbase, hchart0]
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,← mul_assoc]
    ring
  have hfun : (fun u => chartDensityD F M u₀ u i X) =
      fun u => diagonalJacobianD M u₀ u * F u i (diagonalChartD M u₀ u X) := rfl
  have hfinal := hprod.congr_deriv hvalue
  exact hfinal.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => congrFun hfun u)

theorem chartTest3_hasDerivAt {n : ℕ} (h : ℝ → Fin n → ℝ)
    (hdot : Fin n → ℝ) (M : Space d) (u₀ : ℝ) (j : Fin d) (i : Fin n)
    (hh : HasDerivAt (fun u => h u i) (hdot i) u₀) :
    HasDerivAt (fun u => chartTestD h M u₀ u j i) (hdot i - M j*h u₀ i) u₀ := by
  have hd : HasDerivAt (fun u => 1+(u-u₀)*M j) (M j) u₀ :=
    diagonal_factor_hasDerivAt (M j) u₀
  have hquot := hh.div hd (by simp : 1+(u₀-u₀)*M j ≠ 0)
  have hval : (hdot i * (1+(u₀-u₀)*M j) - h u₀ i*M j) /
      (1+(u₀-u₀)*M j)^2 = hdot i-M j*h u₀ i := by norm_num; ring
  have hfun : (fun u => h u i / (1+(u-u₀)*M j)) =
      fun u => chartTestD h M u₀ u j i := by rfl
  exact (hquot.congr_deriv hval).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u => congrFun hfun u)

theorem chartVelocityScore3_base {n : ℕ}
    (T : ℝ → Fin n → Space d → ℝ) (S : ℝ → Fin n → Space d → Space d)
    (M : Space d) (u₀ : ℝ) (i : Fin n) (X : Space d) :
    chartVelocityScoreD T S M u₀ u₀ i X =
      correctedSpeedD (T u₀) (S u₀) M i X := by
  simp only [chartVelocityScoreD, correctedSpeedD, diagonalScaleD,
    diagonalChart3_base, sub_self, zero_mul, add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem chartScore3_base {n : ℕ} (S : ℝ → Fin n → Space d → Space d)
    (M : Space d) (u₀ : ℝ) (i : Fin n) (X : Space d) :
    chartScoreD S M u₀ u₀ i X = S u₀ i X := by
  ext k
  simp [chartScoreD, diagonalChart3_base]

theorem chartTestVector3_base {n : ℕ} (h : ℝ → Fin n → ℝ)
    (M : Space d) (u₀ : ℝ) (j : Fin d) (i : Fin n) :
    chartTestVectorD h M u₀ u₀ j i = coordinateTestVelocityD (h u₀) j i := by
  ext k
  by_cases hk : k = j <;> simp [chartTestVectorD, coordinateTestVelocityD,
    chartTestD, hk]

theorem chartTestVectorDot3_base {n : ℕ} (h hdot : ℝ → Fin n → ℝ)
    (M : Space d) (u₀ : ℝ) (j : Fin d) (i : Fin n) :
    chartTestVectorDotD hdot h M u₀ u₀ j i =
      coordinateTestVelocityD (fun l => hdot u₀ l - M j * h u₀ l) j i := by
  ext k
  by_cases hk : k = j
  · simp [chartTestVectorDotD, chartTestSlopeD, coordinateTestVelocityD, hk, mul_comm]
  · simp [chartTestVectorDotD, coordinateTestVelocityD, hk]

/-- Exact mixed-coordinate score differentiation after the centered diagonal
chart.  The hypotheses `hreg`, `hp`, and `hdom` are precisely the regularity,
pointwise derivative, and compact-interval domination interfaces used by the
already verified Bayes differentiation theorem. -/
theorem chart_mixed_derivD {n : ℕ}
    (w : Fin n → ℝ) (F : ℝ → Fin n → Space d → ℝ)
    (S : ℝ → Fin n → Space d → Space d) (T : ℝ → Fin n → Space d → ℝ)
    (h hdot : ℝ → Fin n → ℝ) (M : Space d) (u₀ : ℝ) (j : Fin d)
    (hreg : ∀ᶠ u in 𝓝 u₀,
      Regular w (fun i X => chartDensityD F M u₀ u i X)
        (chartScoreD S M u₀ u) (chartVelocityScoreD T S M u₀ u))
    (hp : ∀ᶠ q in 𝓝 u₀, ∀ X,
      HasDerivAt
        (fun u => scorePointwiseD w
          (fun u i Y => chartDensityD F M u₀ u i Y)
          (fun u i => chartTestVectorD h M u₀ u j i)
          (fun u => chartScoreD S M u₀ u) u X)
        (scoreDerivativePointwiseD w
          (fun u i Y => chartDensityD F M u₀ u i Y)
          (fun u i => chartTestVectorD h M u₀ u j i)
          (fun u i => chartTestVectorDotD hdot h M u₀ u j i)
          (fun u => chartScoreD S M u₀ u)
          (fun u i Y => chartVelocityScoreD T S M u₀ u i Y)
          (fun u Y => gradD (AngleMix.posterior w
            (fun i Z => chartDensityD F M u₀ u i Z)
            (fun i Z => chartVelocityScoreD T S M u₀ u i Z)) Y)
          q X) q)
    (hdom : Bayes.DominatedAtD w
      (fun u i X => chartDensityD F M u₀ u i X)
      (fun u i => chartTestVectorD h M u₀ u j i)
      (fun u i => chartTestVectorDotD hdot h M u₀ u j i)
      (fun u => chartScoreD S M u₀ u)
      (fun u i X => chartVelocityScoreD T S M u₀ u i X)
      (fun u X => gradD (AngleMix.posterior w
        (fun i Y => chartDensityD F M u₀ u i Y)
        (fun i Y => chartVelocityScoreD T S M u₀ u i Y)) X) u₀) :
    HasDerivAt
      (scoreRepresentationD w
        (fun u i X => chartDensityD F M u₀ u i X)
        (fun u i => chartTestVectorD h M u₀ u j i)
        (fun u => chartScoreD S M u₀ u))
      (mixedScoreValueD w
        (fun u i X => chartDensityD F M u₀ u i X)
        (fun u i => chartTestVectorD h M u₀ u j i)
        (fun u i => chartTestVectorDotD hdot h M u₀ u j i)
        (fun u => chartScoreD S M u₀ u)
        (fun u i X => chartVelocityScoreD T S M u₀ u i X) u₀) u₀ := by
  apply Bayes.differentiateD hreg hp hdom

theorem chart_mixed_base_valueD {n : ℕ}
    (w : Fin n → ℝ) (F : ℝ → Fin n → Space d → ℝ)
    (S : ℝ → Fin n → Space d → Space d) (T : ℝ → Fin n → Space d → ℝ)
    (h hdot : ℝ → Fin n → ℝ) (M : Space d) (u₀ : ℝ) (j : Fin d) :
    mixedScoreValueD w
      (fun u i X => chartDensityD F M u₀ u i X)
      (fun u i => chartTestVectorD h M u₀ u j i)
      (fun u i => chartTestVectorDotD hdot h M u₀ u j i)
      (fun u => chartScoreD S M u₀ u)
      (fun u i X => chartVelocityScoreD T S M u₀ u i X) u₀ =
    mixedScoreValueD w
      (fun _ => F u₀)
      (fun _ i => coordinateTestVelocityD (h u₀) j i)
      (fun _ i => coordinateTestVelocityD (fun l => hdot u₀ l - M j * h u₀ l) j i)
      (fun _ => S u₀)
      (fun _ i X => correctedSpeedD (T u₀) (S u₀) M i X) u₀ := by
  have hR : (fun i X => chartDensityD F M u₀ u₀ i X) = F u₀ := by
    funext i X
    exact chartDensity3_base F M u₀ i X
  have hV : (fun i => chartTestVectorD h M u₀ u₀ j i) =
      (fun i => coordinateTestVelocityD (h u₀) j i) := by
    funext i
    exact chartTestVector3_base h M u₀ j i
  have hVdot : (fun i => chartTestVectorDotD hdot h M u₀ u₀ j i) =
      (fun i => coordinateTestVelocityD (fun l => hdot u₀ l - M j * h u₀ l) j i) := by
    funext i
    exact chartTestVectorDot3_base h hdot M u₀ j i
  have hS : (fun i X => chartScoreD S M u₀ u₀ i X) = S u₀ := by
    funext i X
    exact chartScore3_base S M u₀ i X
  have hT : (fun i X => chartVelocityScoreD T S M u₀ u₀ i X) =
      (fun i X => correctedSpeedD (T u₀) (S u₀) M i X) := by
    funext i X
    exact chartVelocityScore3_base T S M u₀ i X
  simp [mixedScoreValueD, hR, hV, hVdot, hS, hT]

end Flex
end
end Landau.Sharp
