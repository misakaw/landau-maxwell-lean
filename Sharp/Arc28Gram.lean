module
public import Sharp.Arc28Family
public import Sharp.ScoreMom28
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

namespace Sym

variable {P : Sym}

theorem Pos.score_cov (hp : P.Pos) :
    scoreCovariance P.factor = P.prec := by
  unfold scoreCovariance
  rw [hp.pair,hp.pair,hp.pair]
  simp [Sym.pair,e]

theorem Pos.cross_variance (hp : P.Pos) :
    (∑ j, (P.factor (e j) 1)^2) = P.c := by
  have ha := hp.1
  rw [Fin.sum_univ_two,hp.factor_apply,hp.factor_apply]
  simp [lowerMap,e,div_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hp.2.le]
  field_simp
  unfold det
  ring

theorem Pos.quadratic (hp : P.Pos) (Y m : Point2) (B : Sym) :
    scoreQuadratic P.factor Y m B = P.logSpeed B Y m := by
  funext X
  simp only [scoreQuadratic,logSpeed,hp.score_eq,hp.score_cov]

theorem Pos.score_moments (hp : P.Pos) (Y m : Point2) (B : Sym) :
    let H := scoreCovariance P.factor
    (⟨H.a,H.c,Y 1,(Y 1)^2+∑ j, (P.factor (e j) 1)^2,
      H.form (m 0) (m 1)+scoreQuadraticVariance H B⟩ : Moments) =
      gaussianValues P B Y m := by
  dsimp only
  rw [hp.score_cov,hp.cross_variance,add_comm ((Y 1)^2)]
  have hh : P.prec.tracePair B = B.tracePair P.prec := by unfold tracePair; ring
  simp only [gaussianValues,scoreQuadraticVariance,traceCost,hh]

end Sym

#print axioms Sym.Pos.quadratic
#print axioms Sym.Pos.score_moments

end Arc

end
end Landau.Sharp
