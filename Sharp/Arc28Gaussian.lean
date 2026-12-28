module
public import Sharp.Arc28Gram
public import Sharp.Arc28Budget
public import Sharp.ScoreMom28Eval
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open AngleMix TiltMixed ScoreMom28

theorem analytic_integrals : GaussianIntegrals := by
  intro P hp Y m B
  have ht : affineScoreMoments P.factor Y m B = gaussianValues P B Y m := by
    simpa only [affineScoreMoments,physicalVarianceOne,physicalRowOne,dot2,sq] using
      hp.score_moments Y m B
  have hd : affineGaussianDensity P.factor Y = P.normal Y := funext (hp.density_eq Y)
  have hs : affineGaussianScore P.factor Y = P.score Y := funext (hp.score_eq Y)
  simpa only [hd,hs,hp.quadratic,ht] using affineGaussian_evaluates P.factor Y m B

theorem actual_budget {m N : ℕ} {D : ℝ} {p₀ A Z : Fin m → ℝ}
    (hx : x ∈ Ioo (0:ℝ) (3/25)) (hy : y ∈ Icc (0:ℝ) (3/5))
    (hn : 0 < N) (hb : b ∈ Icc (0:ℝ) 1)
    (hl : Labels p₀ A Z D y) (hd : D ≤ 2-x*y) (ht : IntegrableTerms N y) :
    Estimate x y b (slopeX p₀ A Z N y x b) (endMeans N y x) :=
  mixed_budget hx hy hn hb hl hd ht analytic_integrals

#print axioms analytic_integrals
#print axioms actual_budget

end Arc

end
end Landau.Sharp
