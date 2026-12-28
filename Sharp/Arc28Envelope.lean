module
public import Sharp.Arc28Relative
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

namespace Slide

variable {n : ℕ} {w : Fin n → ℝ} {P : Fin n → Sym} {Y V : Fin n → Point2}

def limitLine (P : Sym) (Y V X : Point2) :=
  |coeff P Y V X|+|P.prec.form (V 0) (V 1)|

def major (P : Fin n → Sym) (Y V : Fin n → Point2) (X : Point2) :=
  ∑ i, limitLine (P i) (Y i) (V i) X

theorem coeff_le (P : Sym) (Y V X : Point2) (ht : |t| ≤ 1) :
    |coeff P (Y+t • V) V X| ≤ limitLine P Y V X := by
  have he : coeff P (Y+t • V) V X = coeff P Y V X - t*P.prec.form (V 0) (V 1) := by
    simp only [coeff,Sym.score,dot2,Fin.sum_univ_two,Sym.form,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) ht)

theorem coord_integrable {Q : Sym} (hq : Q.Pos) (Z : Point2) (j : Fin 2) :
    Integrable (fun X => Q.normal Z X*X j) := by
  apply ((hq.integrable Z).add (hq.second Z)).mono'
    (((hq.smooth Z).continuous.mul (continuous_apply j)).aestronglyMeasurable)
  filter_upwards with X
  rw [Real.norm_eq_abs,Pi.mul_apply,Pi.add_apply,abs_mul,abs_of_pos (hq.normal_pos _ _)]
  exact (mul_le_mul_of_nonneg_left (coord_bound j X) (hq.normal_pos Z X).le).trans_eq (by ring)

theorem coeff_integrable {Q : Sym} (hq : Q.Pos) (Z : Point2) (P : Sym) (Y V : Point2) :
    Integrable (fun X => Q.normal Z X*coeff P Y V X) := by
  let A := V 0*P.prec.a+V 1*P.prec.b
  let B := V 0*P.prec.b+V 1*P.prec.c
  have hh := (((coord_integrable hq Z 0).const_mul A).add
    ((coord_integrable hq Z 1).const_mul B)).sub ((hq.integrable Z).const_mul (A*Y 0+B*Y 1))
  convert hh using 1
  funext X
  simp only [Pi.sub_apply,Pi.add_apply,coeff,dot2,Sym.score,Fin.sum_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one,A,B]
  ring

theorem major_integrable {Q : Sym} (hq : Q.Pos) (Z : Point2) (P : Fin n → Sym)
    (Y V : Fin n → Point2) : Integrable (fun X => Q.normal Z X*major P Y V X) := by
  simp only [major,Finset.mul_sum]
  apply integrable_finsetSum
  intro i _
  have hh := (coeff_integrable hq Z (P i) (Y i) (V i)).abs.add
    ((hq.integrable Z).mul_const |(P i).prec.form (V i 0) (V i 1)|)
  convert hh using 1
  funext X
  rw [Pi.add_apply,limitLine,mul_add,abs_mul,abs_of_pos (hq.normal_pos _ _)]

theorem velocity_le (h : Proper w P) (Y V : Fin n → Point2) (X : Point2) (ht : |t| ≤ 1) :
    |velocity w P (move Y V t) V X| ≤ major P Y V X := by
  have hp : TiltMixed.Positive w (kernel P (move Y V t)) X :=
    ⟨fun i => mul_nonneg (h.nonneg i) ((h.pos i).normal_pos _ _).le,h.lower _ _⟩
  rw [velocity,posterior_eq_sum_weights]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have hb : posteriorWeight w (kernel P (move Y V t)) i X ≤ 1 :=
    (Finset.single_le_sum (f:=fun j => posteriorWeight w (kernel P (move Y V t)) j X)
      (fun j _ => hp.weights j) (Finset.mem_univ i)).trans_eq (posteriorWeight_sum _ _ _ hp.pos.ne')
  rw [abs_mul,abs_of_nonneg (hp.weights _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans (coeff_le _ _ _ _ ht)

#print axioms major_integrable
#print axioms velocity_le

end Slide

end Arc

end
end Landau.Sharp
