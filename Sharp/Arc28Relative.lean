module
public import Sharp.Arc28Slide
public import Sharp.AngleMix28GaussianPath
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

def coeff (P : Sym) (Y V X : Point2) := dot2 V (P.score Y X)

def kernel (P : Fin n → Sym) (Y : Fin n → Point2) (i : Fin n) := (P i).normal (Y i)

def rate (P : Fin n → Sym) (Y V : Fin n → Point2) (i : Fin n) :=
  coeff (P i) (Y i) (V i)

def velocity (w : Fin n → ℝ) (P : Fin n → Sym) (Y V : Fin n → Point2) :=
  posterior w (kernel P Y) (rate P Y V)

def drift (w : Fin n → ℝ) (P : Fin n → Sym) (Y V : Fin n → Point2)
    (i : Fin n) (t : ℝ) (X : Point2) :=
  w i*(P i).normal (Y i) X * velocity w P (move Y (relative V i) t) (relative V i) X

theorem linear_step {A : Sym} (h : A.Pos) (m g X : Point2) (t : ℝ) :
    HasDerivAt (fun q : ℝ => A.normal (m+q • g) X)
      (A.normal (m+t • g) X*coeff A (m+t • g) g X) t := by
  have hd : TensorDeriv t (fun _ => A) ⟨0,0,0⟩ :=
    ⟨hasDerivAt_const _ _,hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  have hg (j : Fin 2) : HasDerivAt (fun q : ℝ => (m+q • g) j) (g j) t := by
    simpa only [one_mul] using! ((hasDerivAt_id' t).mul_const (g j)).const_add (m j)
  simpa only [coeff,Sym.logSpeed,Sym.form,Sym.tracePair,zero_mul,mul_zero,add_zero,
    sub_zero,zero_div] using normal_hasDerivAt_logSpeed (fun _ => A)
      (fun q : ℝ => m+q • g) ⟨0,0,0⟩ g t X hd hg h

theorem log_deriv (h : Proper w P) (Y V : Fin n → Point2) (X : Point2) (t : ℝ) :
    HasDerivAt (fun q => Real.log (ensemble w P (move Y V q) X))
      (velocity w P (move Y V t) V X) t := by
  have hd := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ =>
    (linear_step (h.pos i) (Y i) (V i) X t).const_mul (w i))
  apply (hd.log (h.lower (move Y V t) X).ne').congr_deriv
  unfold velocity posterior numerator kernel rate move
  simp only [mul_assoc]
  rfl

theorem drift_id (h : Proper w P) (Y V : Fin n → Point2) (i : Fin n) (t : ℝ) (X : Point2) :
    HasDerivAt (fun q => carried w P Y V i q X) (drift w P Y V i t X) t :=
  (log_deriv h Y (relative V i) X t).const_mul _

theorem continuous_coeff (P : Sym) (Y V : Point2) : Continuous (coeff P Y V) := by
  unfold coeff dot2
  simp only [Fin.sum_univ_two,Sym.score,Matrix.cons_val_zero,Matrix.cons_val_one]
  fun_prop

theorem continuous_velocity (h : Proper w P) (Y V : Fin n → Point2) :
    Continuous (velocity w P Y V) := by
  have ht : Continuous (numerator w (kernel P Y) (rate P Y V)) :=
    continuous_finsetSum _ (fun i _ =>
      (continuous_const.mul ((h.pos i).smooth _).continuous).mul (continuous_coeff _ _ _))
  exact ht.div (h.continuous Y) (fun X => (h.lower Y X).ne')

#print axioms drift_id
#print axioms continuous_velocity

end Slide

end Arc

end
end Landau.Sharp
