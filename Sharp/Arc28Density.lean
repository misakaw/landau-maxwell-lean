module
public import Sharp.Arc28Factor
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


open AngleMix

namespace Sym
variable {P : Sym}

theorem Pos.inverse_zero (hp : P.Pos) (X : Point2) :
    P.factor.symm X 0 = X 0/Real.sqrt P.a := by
  rw [hp.inverse_apply]
  rfl

theorem Pos.inverse_one (hp : P.Pos) (X : Point2) :
    P.factor.symm X 1 = (P.a*X 1-P.b*X 0)/(Real.sqrt P.a*Real.sqrt P.det) := by
  rw [hp.inverse_apply]
  have ha := Real.sqrt_pos.mpr hp.1
  have ht := Real.sqrt_pos.mpr hp.2
  change (Real.sqrt P.a*X 1-P.b*(X 0/Real.sqrt P.a))/Real.sqrt P.det = _
  field_simp
  rw [Real.sq_sqrt hp.1.le]
  ring

theorem Pos.pair (hp : P.Pos) (X Y : Point2) :
    dot2 (P.factor.symm X) (P.factor.symm Y) = P.prec.pair (X 0) (X 1) (Y 0) (Y 1) := by
  rw [dot2,Fin.sum_univ_two,hp.inverse_zero,hp.inverse_zero,hp.inverse_one,hp.inverse_one,
    div_mul_div_comm,div_mul_div_comm,← sq,← sq,mul_pow,Real.sq_sqrt hp.1.le,Real.sq_sqrt hp.2.le]
  have ha := hp.1
  have ht := hp.2
  simp only [prec,adj,times,Sym.pair]
  field_simp
  unfold det
  ring

theorem Pos.r2_eq (hp : P.Pos) (X : Point2) :
    r2 (P.factor.symm X) = P.prec.form (X 0) (X 1) := by
  rw [show r2 (P.factor.symm X) = dot2 (P.factor.symm X) (P.factor.symm X) by
    simp only [r2,dot2,sq],hp.pair]
  unfold Sym.pair form
  ring

theorem Pos.density_eq (hp : P.Pos) (Y X : Point2) :
    affineGaussianDensity P.factor Y X = P.normal Y X := by
  simp only [affineGaussianDensity,hp.jacobian,gauss,hp.r2_eq,Pi.sub_apply,mul_one,normal]

theorem Pos.score_eq (hp : P.Pos) (Y X : Point2) :
    affineGaussianScore P.factor Y X = P.score Y X := by
  funext i
  change dot2 (P.factor.symm (e i)) (P.factor.symm (X-Y)) = _
  rw [hp.pair]
  fin_cases i <;> simp [e,Sym.pair,score]

end Sym

#print axioms Sym.Pos.density_eq
#print axioms Sym.Pos.score_eq

end Arc

end
end Landau.Sharp
