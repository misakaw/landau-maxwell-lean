module
public import Sharp.TriEntropy28Masks
public import Mathlib.Algebra.QuadraticDiscriminant
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

variable {C P : Fin n → TriGauss.Mat} {Y H V : Fin n → Point3}

/-- The reflected score is 2p+S. Its conditional squared norm equals
the conditional squared norm of S since the posterior mean of S is -p. -/
theorem reflected_nonneg (w H S : Fin n → ℝ) (x c : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hc : ∑ i, w i*(S i+c) = 0) :
    0 ≤ (∑ i, w i*(H i)^2)*(x*x) + 4*(∑ i, w i*(H i*c))*x +
      (∑ i, w i*(S i)^2) + 2*x*(∑ i, w i*(H i*S i)) := by
  have hh : 0 ≤ ∑ i, w i*(x*H i + 2*c + S i)^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  refine hh.trans_eq ?_
  conv_rhs => rw [← add_zero (_ + 2*x*_ ),← mul_zero (4*c),← hc]
  simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

def column (j : Fin 3) (H : Fin n → ℝ) : Fin n → Point3 :=
  fun i => Pi.single j (H i)

theorem dot_column (j : Fin 3) (H : Fin n → ℝ) (i : Fin n) (X : Point3) :
    dot3 (column j H i) X = H i * X j := by
  simp [dot3,column,Pi.single_apply]

theorem Proper.posterior_center (h : Proper w C) (Y : Fin n → Point3) (X : Point3)
    (j : Fin 3) :
    ∑ i, w i * kernel C Y i X *
      (field C Y i X j + observedNegativeScore3 w (kernel C Y) (field C Y) X j) = 0 := by
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,observedNegativeScore3]
  change numerator w (kernel C Y) (fun i x => field C Y i x j) X +
    density w (kernel C Y) X * (-posterior w (kernel C Y) (fun i x => field C Y i x j) X) = 0
  rw [posterior,mul_neg,mul_div_cancel₀ _ (show density w (kernel C Y) X ≠ 0 from (h.pos Y X).ne'),add_neg_cancel]

theorem Proper.reflected (h : Proper w C) (Y : Fin n → Point3) (H : Fin n → ℝ)
    (j : Fin 3) (x : ℝ) (X : Point3) :
    0 ≤ (∑ i, w i*kernel C Y i X*(H i)^2)*(x*x) +
      4*firstTerm3 w (kernel C Y) (column j H) (field C Y) X*x +
      (∑ i, w i*kernel C Y i X*(field C Y i X j)^2) +
      2*x*drift w C Y (column j H) X := by
  simp only [firstTerm3,numerator,dot_column,drift,velocityScore3]
  exact reflected_nonneg _ _ _ _ _ (fun i => mul_nonneg (h.wt i)
    (normal_pos (h.spd i) _ _).le) (h.posterior_center Y X j)

#print axioms Proper.reflected

end TriEntropy
end
end Landau.Sharp
