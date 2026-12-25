module
public import Sharp.OffsetBound
public import Sharp.Core
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

variable {δ A B : ℝ}


def sliceValue (ν : Curve d) (n : ℕ) (x : ℝ) :=
  (Real.exp (2*x)-1) * along (flowCoeff ν (regR n) (regS n)) (flowLog ν (regR n) (regS n)) x

/-- The regularized value is itself bounded by the original supremum.
The transfer uses the original smooth initial-data class. -/
theorem sliceValue_le (hv : MomentFlow ν) (ht : 0 < t) (n : ℕ) :
    sliceValue ν n t ≤ Twin.bestConstant d := by
  have hd := hv.dim
  have hu : closedD (flowDensity ν (regR n) (regS n) t) ≤ JQHL.supremum d t := by
    rw [JQHL.supremum_eq d ht.le]
    exact (hv.smoothDatum (rescaling_reg n)).le_sup t
  have hb : BddAbove (scaledSupremum d '' Ioi (0:ℝ)) := by
    refine ⟨Improved.bound d,?_⟩
    rintro _ ⟨r,hr,rfl⟩
    exact Improved.all_times hd hr
  have hbest : scaledSupremum d t ≤ Twin.bestConstant d := le_csSup hb ⟨t,ht,rfl⟩
  rw [sliceValue,← (hv.closed_smoothed (rescaling_reg n) ht.le).2]
  exact le_trans (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (fixed_time_bounds (static_estimate hd) hd ht).1 hu)
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by linarith)))) hbest

/-- Cost after removing the square in the trace comparison. -/
def sliceCost (ν : Curve d) (n : ℕ) (x : ℝ) :=
  let M := flowCoeff ν (regR n) (regS n)
  let U := flowLog ν (regR n) (regS n)
  let Y := along M U x
  2*(Real.exp (2*x)-1)*Y + (Real.exp (2*x)-1)^2*(Y+rate M U x/2)
    + (sliceValue ν n x-(d:ℝ))^2/(d:ℝ) - (d:ℝ)

theorem cost_witness (hv : MomentFlow ν) (ht : 0 < t) {k : ℝ} (hk : 0 ≤ k)
    (h : (d:ℝ)+k < ScaledD ν t) :
    ∃ x, 0 < x ∧ x ≤ t ∧ ∃ n : ℕ,
      Regular (flowLog ν (regR n) (regS n) x) ∧ (d:ℝ)+k < sliceValue ν n x ∧
      k+k^2/(d:ℝ) < sliceCost ν n x := by
  by_contra! hn
  apply h.not_ge
  apply cost_criterion hv ht hk
  intro x hx hxt n
  dsimp only
  intro hr he
  have hb := hn x hx hxt n hr he
  rw [sliceCost,sub_le_iff_le_add,add_comm _ (d:ℝ)] at hb
  exact hb

#print axioms sliceValue_le
#print axioms cost_witness

end
end Landau.Sharp
