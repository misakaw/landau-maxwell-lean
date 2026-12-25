module
public import Sharp.AxisFlow
public import Sharp.FisherClock
public import Sharp.MaxInfo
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


/-- Translation Fisher control for a genuine regularized weak flow.
The minimum is taken over the initial diffusivities. -/
theorem physical_clock (hv : MomentFlow ν) (ht : 0 ≤ t)
    (hδ : MinDiffusion (ν 0) δ) {r s : ℝ} (hrs : Rescaling r s) (i : Fin d) :
    bandClock d δ t * info (flowLog ν r s t) i ≤ 1 := by
  have hd := hv.dim
  let I := fun j τ => info (flowLog ν r s τ) j
  apply coordinate_product_cap hd (q := order d) rfl ht (bandClock d δ)
    (lowerCoeff d δ) I (bandClock_ac d δ t)
    (fun j => (hv.coordinate_ac j hrs le_rfl ht).1)
    (bandClock_zero d δ) _ _ _ (coordinate_ode hv ht hδ hrs) i
  · intro x hx
    have hx₀ : 0 ≤ scale x := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hx.1]))
    have he := mul_nonneg hδ.1 (Real.exp_pos (-2*x)).le
    exact ⟨(mul_nonneg hx₀ (add_nonneg hx₀ he)).trans
      (bandClock_lower hd hδ.1 hδ.2.1 hx.1),fun j => energy_nonneg _ _⟩
  · exact ae_of_all _ fun _ hx => lowerCoeff_nonneg hd hδ.1 hx.1
  exact ae_of_all _ fun x _ => by
    rw [(bandClock_hasDerivAt hd (δ := δ) x).deriv]
    unfold lowerCoeff
    ring

theorem physical_axes (hv : MomentFlow ν) (hδ : MinDiffusion (ν 0) δ) : AxisDominance ν δ := by
  intro x hx n i
  exact le_trans (mul_le_mul_of_nonneg_right
    (bandClock_lower hv.dim hδ.1 hδ.2.1 hx.le) (energy_nonneg _ _))
    (physical_clock hv hx.le hδ (rescaling_reg n) i)

#print axioms physical_clock
#print axioms physical_axes

end
end Landau.Sharp
