module
public import Sharp.TriBayes28UniformDomination
public import Sharp.TriGauss28Differential
public import Sharp.TriSpeed28Det
public import Mathlib.Analysis.Calculus.Deriv.Prod
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Filter
open scoped Matrix Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace TriBayes

private theorem mul3_hasDerivAt (f g h : ℝ → ℝ) (df dg dh t : ℝ)
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) (hh : HasDerivAt h dh t) :
    HasDerivAt (fun s => f s * g s * h s)
      (df * g t * h t + f t * dg * h t + f t * g t * dh) t := by
  have hraw := (hf.mul hg).mul hh
  apply hraw.congr_deriv
  simp only [Pi.mul_apply]
  ring

/-- The infinitesimal diagonal chart `X ↦ (I+(u-u₀)M)X`. -/
def diagonalChart3 (M : Point3) (u₀ u : ℝ) (X : Point3) : Point3 :=
  fun k => (1 + (u-u₀)*M k) * X k

def diagonalJacobian3 (M : Point3) (u₀ u : ℝ) : ℝ :=
  (1 + (u-u₀)*M 0) * (1 + (u-u₀)*M 1) * (1 + (u-u₀)*M 2)

def chartDensity3 {n : ℕ} (F : ℝ → Fin n → Point3 → ℝ)
    (M : Point3) (u₀ u : ℝ) (i : Fin n) (X : Point3) : ℝ :=
  diagonalJacobian3 M u₀ u * F u i (diagonalChart3 M u₀ u X)

def chartScore3 {n : ℕ} (S : ℝ → Fin n → Point3 → Point3)
    (M : Point3) (u₀ u : ℝ) (i : Fin n) (X : Point3) : Point3 :=
  fun j => (1 + (u-u₀)*M j) * S u i (diagonalChart3 M u₀ u X) j

def chartTest3 {n : ℕ} (h : ℝ → Fin n → ℝ)
    (M : Point3) (u₀ u : ℝ) (j : Fin 3) (i : Fin n) : ℝ :=
  h u i / (1 + (u-u₀)*M j)

def correctedSpeed3 {n : ℕ} (T : Fin n → Point3 → ℝ)
    (S : Fin n → Point3 → Point3) (M : Point3) (i : Fin n) (X : Point3) : ℝ :=
  T i X + ∑ k, M k * (1 - X k * S i X k)

def diagonalScale3 (M : Point3) (u₀ u : ℝ) (k : Fin 3) : ℝ :=
  1 + (u-u₀)*M k

/-- The parameter score after changing coordinates by the centered diagonal chart. -/
def chartVelocityScore3 {n : ℕ} (T : ℝ → Fin n → Point3 → ℝ)
    (S : ℝ → Fin n → Point3 → Point3) (M : Point3) (u₀ u : ℝ)
    (i : Fin n) (X : Point3) : ℝ :=
  T u i (diagonalChart3 M u₀ u X) +
    ∑ k, (M k / diagonalScale3 M u₀ u k -
      M k * X k * S u i (diagonalChart3 M u₀ u X) k)

def coordinateTestVelocity3 {n : ℕ} (a : Fin n → ℝ) (j : Fin 3) (i : Fin n) : Point3 :=
  fun k => if k = j then a i else 0

def chartTestVector3 {n : ℕ} (h : ℝ → Fin n → ℝ)
    (M : Point3) (u₀ u : ℝ) (j : Fin 3) (i : Fin n) : Point3 :=
  coordinateTestVelocity3 (fun l => chartTest3 h M u₀ u j l) j i

def chartTestSlope3 {n : ℕ} (hdot h : ℝ → Fin n → ℝ)
    (M : Point3) (u₀ u : ℝ) (j : Fin 3) (i : Fin n) : ℝ :=
  hdot u i / (1 + (u-u₀)*M j) -
    h u i * M j / (1 + (u-u₀)*M j)^2

def chartTestVectorDot3 {n : ℕ} (hdot : ℝ → Fin n → ℝ)
    (h : ℝ → Fin n → ℝ) (M : Point3) (u₀ u : ℝ)
    (j : Fin 3) (i : Fin n) : Point3 :=
  coordinateTestVelocity3 (fun l => chartTestSlope3 hdot h M u₀ u j l) j i

def gaussianFamily3 {n : ℕ} (Q : ℝ → Fin n → TriGauss.Mat)
    (Y : ℝ → Fin n → Point3) (u : ℝ) (i : Fin n) (X : Point3) : ℝ :=
  TriGauss.normal (Q u i) (Y u i) X

def gaussianScoreFamily3 {n : ℕ} (Q : ℝ → Fin n → TriGauss.Mat)
    (Y : ℝ → Fin n → Point3) (u : ℝ) (i : Fin n) (X : Point3) : Point3 :=
  TriGauss.score (Q u i) (Y u i) X

theorem diagonalChart3_base (M X : Point3) (u₀ : ℝ) :
    diagonalChart3 M u₀ u₀ X = X := by
  ext k
  simp [diagonalChart3]

theorem diagonalJacobian3_base (M : Point3) (u₀ : ℝ) :
    diagonalJacobian3 M u₀ u₀ = 1 := by
  simp [diagonalJacobian3]

theorem chartDensity3_base {n : ℕ} (F : ℝ → Fin n → Point3 → ℝ)
    (M : Point3) (u₀ : ℝ) (i : Fin n) (X : Point3) :
    chartDensity3 F M u₀ u₀ i X = F u₀ i X := by
  simp [chartDensity3, diagonalJacobian3_base, diagonalChart3_base]

private theorem diagonal_factor_hasDerivAt (m u₀ : ℝ) :
    HasDerivAt (fun u : ℝ => 1 + (u-u₀)*m) m u₀ := by
  have h := (hasDerivAt_id u₀).sub_const u₀
  have hp := h.mul_const m
  have hs := (hasDerivAt_const u₀ (1:ℝ)).add hp
  exact hs.congr_deriv (by ring)

theorem diagonalJacobian3_hasDerivAt (M : Point3) (u₀ : ℝ) :
    HasDerivAt (diagonalJacobian3 M u₀) (∑ k, M k) u₀ := by
  have h := mul3_hasDerivAt
    (fun u => 1+(u-u₀)*M 0) (fun u => 1+(u-u₀)*M 1) (fun u => 1+(u-u₀)*M 2)
    (M 0) (M 1) (M 2) u₀
    (diagonal_factor_hasDerivAt (M 0) u₀)
    (diagonal_factor_hasDerivAt (M 1) u₀)
    (diagonal_factor_hasDerivAt (M 2) u₀)
  have hfun : diagonalJacobian3 M u₀ = fun u =>
      (1+(u-u₀)*M 0)*(1+(u-u₀)*M 1)*(1+(u-u₀)*M 2) := rfl
  rw [hfun]
  exact h.congr_deriv (by
    simp only [sub_self, zero_mul, add_zero, one_mul]
    simp [Fin.sum_univ_succ]
    ring)

/-- A first order joint parameter/spatial score identity.  This is the only
joint derivative input needed to compute the centered linear chart correction. -/
structure JointScoreJet3 {n : ℕ} (F : ℝ → Fin n → Point3 → ℝ)
    (S : Fin n → Point3 → Point3) (T : Fin n → Point3 → ℝ)
    (u₀ : ℝ) where
  L : Fin n → Point3 → (ℝ × Point3) →L[ℝ] ℝ
  hasFDeriv : ∀ i X, HasFDerivAt (fun p : ℝ × Point3 => F p.1 i p.2)
    (L i X) (u₀,X)
  formula : ∀ i X d,
    L i X d = F u₀ i X * (d.1*T i X - dot3 d.2 (S i X))

theorem JointScoreJet3.chartDensity_hasDerivAt {n : ℕ}
    {F : ℝ → Fin n → Point3 → ℝ} {S : Fin n → Point3 → Point3}
    {T : Fin n → Point3 → ℝ} {u₀ : ℝ}
    (hjet : JointScoreJet3 F S T u₀) (M : Point3) (i : Fin n) (X : Point3) :
    HasDerivAt (fun u => chartDensity3 F M u₀ u i X)
      (chartDensity3 F M u₀ u₀ i X * correctedSpeed3 T S M i X) u₀ := by
  let arg : ℝ → ℝ × Point3 := fun u => (u, diagonalChart3 M u₀ u X)
  have hcoord (k : Fin 3) : HasDerivAt (fun u => diagonalChart3 M u₀ u X k)
      (M k * X k) u₀ := by
    have h := diagonal_factor_hasDerivAt (M k) u₀
    simpa [diagonalChart3] using h.mul_const (X k)
  have hchart : HasDerivAt (fun u => diagonalChart3 M u₀ u X)
      (fun k => M k * X k) u₀ := by
    apply hasDerivAt_pi.mpr
    exact hcoord
  have harg : HasDerivAt arg (1, fun k => M k * X k) u₀ := by
    dsimp [arg]
    exact (hasDerivAt_id u₀).prodMk hchart
  have harg0 : arg u₀ = (u₀, X) := by
    simp [arg, diagonalChart3_base]
  have hF : HasFDerivAt (fun p : ℝ × Point3 => F p.1 i p.2) (hjet.L i X) (arg u₀) := by
    rw [harg0]
    exact hjet.hasFDeriv i X
  have hcompose := hF.comp_hasDerivAt u₀ harg
  have hcompose' : HasDerivAt (fun u => F u i (diagonalChart3 M u₀ u X))
      (F u₀ i X * (T i X - dot3 (fun k => M k * X k) (S i X))) u₀ := by
    have hv := hcompose.congr_deriv (hjet.formula i X (1, fun k => M k * X k))
    have hv' : HasDerivAt ((fun p : ℝ × Point3 => F p.1 i p.2) ∘ arg)
        (F u₀ i X * (T i X - dot3 (fun k => M k * X k) (S i X))) u₀ := by
      simpa [dot3] using hv
    have heq : (fun u => F (arg u).1 i (arg u).2) =
        fun u => F u i (diagonalChart3 M u₀ u X) := by rfl
    exact hv'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => congrFun heq u)
  have hjac := diagonalJacobian3_hasDerivAt M u₀
  have hprod := hjac.mul hcompose'
  have hbase : diagonalJacobian3 M u₀ u₀ = 1 := diagonalJacobian3_base M u₀
  have hchart0 : diagonalChart3 M u₀ u₀ X = X := diagonalChart3_base M X u₀
  rw [hchart0] at hprod
  have hvalue : (∑ k, M k) * F u₀ i X +
      diagonalJacobian3 M u₀ u₀ *
        (F u₀ i X * (T i X - dot3 (fun k => M k * X k) (S i X))) =
      chartDensity3 F M u₀ u₀ i X * correctedSpeed3 T S M i X := by
    dsimp [chartDensity3,correctedSpeed3,dot3]
    rw [hbase, hchart0]
    simp only [Fin.sum_univ_succ]
    ring
  have hfun : (fun u => chartDensity3 F M u₀ u i X) =
      fun u => diagonalJacobian3 M u₀ u * F u i (diagonalChart3 M u₀ u X) := rfl
  have hfinal := hprod.congr_deriv hvalue
  exact hfinal.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => congrFun hfun u)

theorem chartTest3_hasDerivAt {n : ℕ} (h : ℝ → Fin n → ℝ)
    (hdot : Fin n → ℝ) (M : Point3) (u₀ : ℝ) (j : Fin 3) (i : Fin n)
    (hh : HasDerivAt (fun u => h u i) (hdot i) u₀) :
    HasDerivAt (fun u => chartTest3 h M u₀ u j i) (hdot i - M j*h u₀ i) u₀ := by
  have hd : HasDerivAt (fun u => 1+(u-u₀)*M j) (M j) u₀ :=
    diagonal_factor_hasDerivAt (M j) u₀
  have hquot := hh.div hd (by simp : 1+(u₀-u₀)*M j ≠ 0)
  have hval : (hdot i * (1+(u₀-u₀)*M j) - h u₀ i*M j) /
      (1+(u₀-u₀)*M j)^2 = hdot i-M j*h u₀ i := by norm_num; ring
  have hfun : (fun u => h u i / (1+(u-u₀)*M j)) =
      fun u => chartTest3 h M u₀ u j i := by rfl
  exact (hquot.congr_deriv hval).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u => congrFun hfun u)

theorem chartVelocityScore3_base {n : ℕ}
    (T : ℝ → Fin n → Point3 → ℝ) (S : ℝ → Fin n → Point3 → Point3)
    (M : Point3) (u₀ : ℝ) (i : Fin n) (X : Point3) :
    chartVelocityScore3 T S M u₀ u₀ i X =
      correctedSpeed3 (T u₀) (S u₀) M i X := by
  simp only [chartVelocityScore3, correctedSpeed3, diagonalScale3,
    diagonalChart3_base, sub_self, zero_mul, add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem chartScore3_base {n : ℕ} (S : ℝ → Fin n → Point3 → Point3)
    (M : Point3) (u₀ : ℝ) (i : Fin n) (X : Point3) :
    chartScore3 S M u₀ u₀ i X = S u₀ i X := by
  ext k
  simp [chartScore3, diagonalChart3_base]

theorem chartTestVector3_base {n : ℕ} (h : ℝ → Fin n → ℝ)
    (M : Point3) (u₀ : ℝ) (j : Fin 3) (i : Fin n) :
    chartTestVector3 h M u₀ u₀ j i = coordinateTestVelocity3 (h u₀) j i := by
  ext k
  by_cases hk : k = j <;> simp [chartTestVector3, coordinateTestVelocity3,
    chartTest3, hk]

theorem chartTestVectorDot3_base {n : ℕ} (h hdot : ℝ → Fin n → ℝ)
    (M : Point3) (u₀ : ℝ) (j : Fin 3) (i : Fin n) :
    chartTestVectorDot3 hdot h M u₀ u₀ j i =
      coordinateTestVelocity3 (fun l => hdot u₀ l - M j * h u₀ l) j i := by
  ext k
  by_cases hk : k = j
  · simp [chartTestVectorDot3, chartTestSlope3, coordinateTestVelocity3, hk, mul_comm]
  · simp [chartTestVectorDot3, coordinateTestVelocity3, hk]

/-- Exact mixed-coordinate score differentiation after the centered diagonal
chart.  The hypotheses `hreg`, `hp`, and `hdom` are precisely the regularity,
pointwise derivative, and compact-interval domination interfaces used by the
already verified Bayes differentiation theorem. -/
theorem chart_mixed_deriv3 {n : ℕ}
    (w : Fin n → ℝ) (F : ℝ → Fin n → Point3 → ℝ)
    (S : ℝ → Fin n → Point3 → Point3) (T : ℝ → Fin n → Point3 → ℝ)
    (h hdot : ℝ → Fin n → ℝ) (M : Point3) (u₀ : ℝ) (j : Fin 3)
    (hreg : ∀ᶠ u in 𝓝 u₀,
      Regular w (fun i X => chartDensity3 F M u₀ u i X)
        (chartScore3 S M u₀ u) (chartVelocityScore3 T S M u₀ u))
    (hp : ∀ᶠ q in 𝓝 u₀, ∀ X,
      HasDerivAt
        (fun u => scorePointwise3 w
          (fun u i Y => chartDensity3 F M u₀ u i Y)
          (fun u i => chartTestVector3 h M u₀ u j i)
          (fun u => chartScore3 S M u₀ u) u X)
        (scoreDerivativePointwise3 w
          (fun u i Y => chartDensity3 F M u₀ u i Y)
          (fun u i => chartTestVector3 h M u₀ u j i)
          (fun u i => chartTestVectorDot3 hdot h M u₀ u j i)
          (fun u => chartScore3 S M u₀ u)
          (fun u i Y => chartVelocityScore3 T S M u₀ u i Y)
          (fun u Y => grad3 (AngleMix.posterior w
            (fun i Z => chartDensity3 F M u₀ u i Z)
            (fun i Z => chartVelocityScore3 T S M u₀ u i Z)) Y)
          q X) q)
    (hdom : Bayes.DominatedAt3 w
      (fun u i X => chartDensity3 F M u₀ u i X)
      (fun u i => chartTestVector3 h M u₀ u j i)
      (fun u i => chartTestVectorDot3 hdot h M u₀ u j i)
      (fun u => chartScore3 S M u₀ u)
      (fun u i X => chartVelocityScore3 T S M u₀ u i X)
      (fun u X => grad3 (AngleMix.posterior w
        (fun i Y => chartDensity3 F M u₀ u i Y)
        (fun i Y => chartVelocityScore3 T S M u₀ u i Y)) X) u₀) :
    HasDerivAt
      (scoreRepresentation3 w
        (fun u i X => chartDensity3 F M u₀ u i X)
        (fun u i => chartTestVector3 h M u₀ u j i)
        (fun u => chartScore3 S M u₀ u))
      (mixedScoreValue3 w
        (fun u i X => chartDensity3 F M u₀ u i X)
        (fun u i => chartTestVector3 h M u₀ u j i)
        (fun u i => chartTestVectorDot3 hdot h M u₀ u j i)
        (fun u => chartScore3 S M u₀ u)
        (fun u i X => chartVelocityScore3 T S M u₀ u i X) u₀) u₀ := by
  apply Bayes.differentiate3 hreg hp hdom

theorem chart_mixed_base_value3 {n : ℕ}
    (w : Fin n → ℝ) (F : ℝ → Fin n → Point3 → ℝ)
    (S : ℝ → Fin n → Point3 → Point3) (T : ℝ → Fin n → Point3 → ℝ)
    (h hdot : ℝ → Fin n → ℝ) (M : Point3) (u₀ : ℝ) (j : Fin 3) :
    mixedScoreValue3 w
      (fun u i X => chartDensity3 F M u₀ u i X)
      (fun u i => chartTestVector3 h M u₀ u j i)
      (fun u i => chartTestVectorDot3 hdot h M u₀ u j i)
      (fun u => chartScore3 S M u₀ u)
      (fun u i X => chartVelocityScore3 T S M u₀ u i X) u₀ =
    mixedScoreValue3 w
      (fun _ => F u₀)
      (fun _ i => coordinateTestVelocity3 (h u₀) j i)
      (fun _ i => coordinateTestVelocity3 (fun l => hdot u₀ l - M j * h u₀ l) j i)
      (fun _ => S u₀)
      (fun _ i X => correctedSpeed3 (T u₀) (S u₀) M i X) u₀ := by
  have hR : (fun i X => chartDensity3 F M u₀ u₀ i X) = F u₀ := by
    funext i X
    exact chartDensity3_base F M u₀ i X
  have hV : (fun i => chartTestVector3 h M u₀ u₀ j i) =
      (fun i => coordinateTestVelocity3 (h u₀) j i) := by
    funext i
    exact chartTestVector3_base h M u₀ j i
  have hVdot : (fun i => chartTestVectorDot3 hdot h M u₀ u₀ j i) =
      (fun i => coordinateTestVelocity3 (fun l => hdot u₀ l - M j * h u₀ l) j i) := by
    funext i
    exact chartTestVectorDot3_base h hdot M u₀ j i
  have hS : (fun i X => chartScore3 S M u₀ u₀ i X) = S u₀ := by
    funext i X
    exact chartScore3_base S M u₀ i X
  have hT : (fun i X => chartVelocityScore3 T S M u₀ u₀ i X) =
      (fun i X => correctedSpeed3 (T u₀) (S u₀) M i X) := by
    funext i X
    exact chartVelocityScore3_base T S M u₀ i X
  simp [mixedScoreValue3, hR, hV, hVdot, hS, hT]

end TriBayes
end
end Landau.Sharp
