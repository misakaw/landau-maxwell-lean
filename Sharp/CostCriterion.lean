module
public import Sharp.Supremum
public import Sharp.Excursion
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


/-- On any excursion above d+k the square absorbs a further k^2/d. -/
theorem cost_criterion (hv : MomentFlow ν) (ht : 0 < t) {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ x, 0 < x → x ≤ t → ∀ n : ℕ,
      let M := flowCoeff ν (regR n) (regS n)
      let U := flowLog ν (regR n) (regS n)
      let Y := along M U x
      Regular (U x) → (d:ℝ)+k < (Real.exp (2*x)-1)*Y →
        2*(Real.exp (2*x)-1)*Y + (Real.exp (2*x)-1)^2*(Y+rate M U x/2)
          + ((Real.exp (2*x)-1)*Y-(d:ℝ))^2/(d:ℝ) ≤ (d:ℝ)+(k+k^2/(d:ℝ))) :
    ScaledD ν t ≤ (d:ℝ)+k := by
  have hd := hv.dim
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine cap_of_smoothed hv ht (by positivity) fun n => ?_
  let M := flowCoeff ν (regR n) (regS n)
  let U := flowLog ν (regR n) (regS n)
  let C := (d:ℝ)+k
  have hf := hv.smoothed (b := t) (rescaling_reg n) (le_refl 0)
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mpr
    (hf.rate_integrable ht.le)
  have hw : scaledGap C (along M U) t ≤ 0 := by
    apply positive_scaled ht.le (along M U) (rate M U) hi (fun x hx => hf.balance hx)
    · simp [scaledGap,scale]
    apply (ae_restrict_iff' measurableSet_Icc).mp
    filter_upwards [hf.regular_ae ht.le,(volume.restrict (Icc 0 t)).ae_ne 0,ae_restrict_mem measurableSet_Icc] with x hreg hne hx hxpos
    have := hf.probability x hx
    have hx₀ := lt_of_le_of_ne hx.1 (Ne.symm hne)
    have hex : C < (Real.exp (2*x)-1)*along M U x :=
      sub_pos.mp (pos_of_mul_pos_right hxpos (scale_range hx₀).1.le)
    have hsq := div_le_div_of_nonneg_right (pow_le_pow_left₀ hk
      (show k ≤ (Real.exp (2*x)-1)*along M U x-(d:ℝ) by unfold C at hex; linarith) 2) hp.le
    have hs := h x hx₀ hx.2 n hreg hex
    dsimp only [M,U,C] at hsq hs ⊢
    linarith only [hs,hsq]
  rw [scaledGap] at hw
  have hle := nonpos_of_mul_nonpos_right hw (scale_range ht).1
  have he : 0 < Real.exp (2*t)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  rw [decayCap,le_div_iff₀ he,mul_comm]
  exact sub_nonpos.mp hle


#print axioms cost_criterion

end
end Landau.Sharp
