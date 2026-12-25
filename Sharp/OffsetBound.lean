module
public import Sharp.CostCriterion
public import Sharp.DampedClock
public import Sharp.OffsetRoot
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


theorem damped_axes (hv : MomentFlow ν) (ht : 0 < t) (n : ℕ) (i : Fin d) :
    ((d:ℝ)/order d)*(thermalFactor d t * Real.exp (2*t)^2) *
       scale t^2 * info (flowLog ν (regR n) (regS n) t) i ≤ 1 := by
  have h := physical_clock hv ht.le (min_zero hv) (rescaling_reg n) i
  rw [bandClock,sub_zero,one_mul,zero_mul,add_zero] at h
  exact (mul_le_mul_of_nonneg_right (damped_clock hv.dim ht.le) (energy_nonneg _ _)).trans h

/-- No covariance cutoff, finite initial information or restriction on
the time interval is imposed. -/
theorem offset_all (hv : MomentFlow ν) (ht : 0 < t) :
    ScaledD ν t ≤ (d:ℝ)+offsetRoot d := by
  apply cost_criterion hv ht (offsetRoot_pos hv.dim).le
  intro x hx _ n
  dsimp only
  intro hr _
  rw [offsetRoot_eq hv.dim]
  exact slice_cost hv hx n hr (damped_axes hv hx n)

theorem offset_weak (hw : Weak ν) (hn : Normalized (ν 0)) (ht : 0 < t) :
    ScaledD ν t ≤ (d:ℝ)+offsetRoot d :=
  unframe_bound (fun _ hv _ h => offset_all hv h) hw hn ht

/-- A two-sided bound on the original supremum, in every dimension. -/
theorem offset_bounds (hd : 2 ≤ d) :
    (d:ℝ)+1 ≤ Twin.bestConstant d ∧
    Twin.bestConstant d ≤ (d:ℝ)+offsetRoot d ∧ (d:ℝ)+offsetRoot d < (d:ℝ)+3 :=
  ⟨(Twin.proposition_eight hd).1,
    (supremum_iff hd).mpr (fun _ hv _ ht => offset_all hv ht),
    add_lt_add_right (offsetRoot_lt hd) _⟩

#print axioms damped_axes
#print axioms offset_all
#print axioms offset_weak
#print axioms offset_bounds

end
end Landau.Sharp
