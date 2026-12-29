module
public import Sharp.Turn29CenterMotion
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Turn

namespace Center
open Landau.Sharp.Dual.Turn.Frame
variable {d n : ℕ} {x z M p : Space d} {f : Scalar d} {i j k : Fin d}
  {ν : Curve d} {t s a b T r P : ℝ}

def inputDir (z : Space d) (i j l : Fin d) :=
  (if j = l then z i else 0) - (if i = l then z j else 0)

theorem input_linear (z g : Space d) (i j : Fin d) :
    ∑ l, inputDir z i j l*g l = z i*g j-z j*g i := by
  simp only [inputDir,sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]

theorem input_squared (z p : Space d) (h : i ≠ j) :
    ∑ l, p l*(inputDir z i j l)^2 = input p i j z := by
  have hh (l : Fin d) : p l*(inputDir z i j l)^2 =
      (if j=l then p l*(z i)^2 else 0) + (if i=l then p l*(z j)^2 else 0) := by
    unfold inputDir
    split_ifs with a b
    · exact (h (b.trans a.symm)).elim
    all_goals ring
  simp only [hh,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,input]
  ring

def drift (p z : Space d) (i j : Fin d) (r T t : ℝ) (l : Fin d) :=
  Real.exp (2*(t-T)) * (r*Real.exp (-2*T)*p l*inputDir z i j l)

theorem drift_deriv (p z : Space d) (i j l : Fin d) (r T t : ℝ) :
    HasDerivAt (fun s => drift p z i j r T s l) (2 * drift p z i j r T t l) t := by
  unfold drift
  convert ((((hasDerivAt_id' t).sub_const T).const_mul 2).exp).mul_const
    (r*Real.exp (-2*T)*p l*inputDir z i j l) using 1
  ring

theorem drift_end (hp : ∀ l, 0 < p l) (hP : ∀ l, p l ≤ P) (h : i ≠ j)
    (z x : Space d) (r T : ℝ) (f : Scalar d) :
    score (drift p z i j r T T) z i j (P*r) T f x ≤
      P * (test p i j r f x + r^2*Real.exp (-2*T)^2*input p i j z) := by
  let u := Real.exp (-2*T)
  let v := inputDir z i j
  have hh (l : Fin d) : (shifted (drift p z i j r T T) f x l)^2 ≤
      P*((1/p l)*(D l f x)^2-2*r*u*(v l*D l f x)+r^2*u^2*(p l*(v l)^2)) := by
    have hp' := hp l
    simp only [shifted,drift,sub_self,mul_zero,Real.exp_zero,one_mul]
    change (D l f x - r*u*p l*v l)^2 ≤ _
    have he := mul_le_mul_of_nonneg_right (hP l) (sq_nonneg (D l f x - r*u*p l*v l))
    field_simp
    linarith only [he]
  have hn := Finset.sum_le_sum (s:=Finset.univ) fun l _ => hh l
  unfold v at hn
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    input_squared z p h,input_linear] at hn
  unfold score square centered test dirichlet
  unfold u at hn
  linear_combination hn

#print axioms drift_deriv
#print axioms drift_end

end Center
end Turn
end Dual
end
end Landau.Sharp
