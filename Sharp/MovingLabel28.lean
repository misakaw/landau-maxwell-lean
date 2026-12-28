module
public import Sharp.MovingFrame28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Atom MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- The finite-cloud second moment after applying the moving label map.
The distinguished coordinate is unchanged and every other coordinate is
divided by the square root of the horizon. -/
theorem Cloud.moving_label_second (A : Cloud ι d) (j i : Fin d) {h : ℝ}
    (hh : 0 < h) :
    (∑ k, A.p k*(Moving.label j h (A.z k) i)^2) =
      if i=j then diagonal A.start i else diagonal A.start i/h := by
  by_cases hij : i=j
  · subst i
    simp only [Moving.label,ite_true]
    rw [A.diagonal_start]
  · have hsqrt : (Real.sqrt h)^2=h := Real.sq_sqrt hh.le
    simp only [Moving.label,ite_eq_right hij]
    calc
      (∑ k, A.p k*(A.z k i/Real.sqrt h)^2) =
          (∑ k, A.p k*(A.z k i)^2)/h := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k hk
        rw [div_pow,hsqrt]
        ring
      _ = diagonal A.start i/h := by rw [A.diagonal_start]

/-- A transverse covariance of the form h*D+q*δ becomes
D+q*δ/h after the moving label map. -/
theorem Cloud.moving_label_second_of_covariance (A : Cloud ι d) (j i : Fin d)
    {h D δ : ℝ} (hh : 0 < h) (hij : i≠j)
    (hcov : diagonal A.start i = h*D+order d*δ) :
    (∑ k, A.p k*(Moving.label j h (A.z k) i)^2) =
      D+order d*(δ/h) := by
  rw [moving_label_second A j i hh,ite_eq_right hij,hcov]
  field_simp [ne_of_gt hh]

#print axioms Cloud.moving_label_second
#print axioms Cloud.moving_label_second_of_covariance

end
end Landau.Sharp
