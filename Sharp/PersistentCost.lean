module
public import Sharp.SmoothCore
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


/-- A strict excess at one time persists on every sufficiently small
regularization. For each such regularization there is a regular time
with a strict excess in both the value and the differential cost. -/
theorem persistent_cost (hv : MomentFlow ν) (ht : 0 < t) {k : ℝ} (hk : 0 ≤ k)
    (h : (d:ℝ)+k < ScaledD ν t) :
    ∀ᶠ n : ℕ in atTop, ∃ x, 0 < x ∧ x ≤ t ∧
      Regular (flowLog ν (regR n) (regS n) x) ∧ (d:ℝ)+k < sliceValue ν n x ∧
      k+k^2/(d:ℝ) < sliceCost ν n x := by
  have hd := hv.dim
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have ha := (scaled_limit hv ht ((d:ℝ)+k)).eventually
    (lt_mem_nhds (mul_pos (scale_range ht).1 (sub_pos.mpr h)))
  filter_upwards [ha] with n hn
  by_contra! hh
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
    have hs := hh x hx₀ hx.2 hreg hex
    unfold sliceCost sliceValue at hs
    dsimp only [M,U,C] at hsq hs ⊢
    linarith only [hs,hsq]
  exact hn.not_ge hw

#print axioms persistent_cost

end
end Landau.Sharp
