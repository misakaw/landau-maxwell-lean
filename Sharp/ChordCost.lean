module
public import Sharp.ChordVariance
public import Sharp.ChordBranch
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

def oddTest (M : Space d) (h : ℝ) (a : Event d) (f : Space d → ℝ) (x : Space d) :=
  (f (turn h a x + shift M h a)-f (turn h a x - shift M h a))/2

theorem conditional_square (M : Space d) (h : ℝ) (a : Event d) (f : Space d → ℝ)
    (A : Avg (Space d)) :
    A (fun x => (conditionalStep M h a f x)^2) + (A (oddTest M h a f))^2 ≤
    A.bind (kick M h a) (fun x => f x ^ 2) := by
  refine (add_le_add le_rfl (A.square (oddTest M h a f))).trans_eq ?_
  rw [← A.add]
  change _ = A (fun y => kick M h a y (fun x => f x ^ 2))
  refine congrArg A.val (funext fun x => ?_)
  simp only [conditionalStep,kick,binary,oddTest]
  ring

theorem young_sign {x y c : ℝ} (hh : 0 < h)
    (he : |x-y| ≤ c*h) :
    (1-Real.sqrt h)*y^2 ≤ x^2+c^2*h*Real.sqrt h := by
  have hs := Real.sqrt_pos.mpr hh
  have hm : (x-y)^2 ≤ (c*h)^2 := sq_le_sq.mpr
    (he.trans (le_abs_self _))
  have hsq := sq_nonneg (Real.sqrt h*y+(x-y))
  rw [add_sq,mul_pow,Real.sq_sqrt hh.le] at hsq
  apply le_of_mul_le_mul_left _ hs
  have hu := mul_nonneg hs.le (sq_nonneg (x-y))
  rw [← mul_assoc (Real.sqrt h) (1-Real.sqrt h)]
  simp only [mul_add,mul_sub,mul_one,mul_left_comm (Real.sqrt h) (c^2*h),
    ← sq (Real.sqrt h),Real.sq_sqrt hh.le]
  linarith only [hu,hsq,hm]

#print axioms conditional_square
#print axioms young_sign

end Chord

end
end Landau.Sharp
