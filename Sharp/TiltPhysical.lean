module
public import Sharp.TiltClock
public import Sharp.TiltPass
public import Sharp.TraceAxis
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


theorem tilt_physical {m : ℝ} (hv : MomentFlow ν) (ht : 0 < t)
    (hm : m ∈ Icc (0:ℝ) (1/10)) (he : m = 1/order d)
    (hδ : MinDiffusion (ν 0) ((1+m)/2)) (n : ℕ) (i : Fin d) :
    tiltBand m (scale t) * scale t * info (flowLog ν (regR n) (regS n) t) i ≤ 1 := by
  let I := fun i x => info (flowLog ν (regR n) (regS n) x) i
  have hd := hv.dim
  have hq := order_pos hd
  have h₀ := hm.1
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hn : (d:ℝ)/order d=1+m := by rw [he];field_simp;unfold order;ring
  have hs := rescaling_reg n
  have hδ' : MinDiffusion (ν 0) (1/2) :=
    ⟨by norm_num,by norm_num,fun j => le_trans (by linarith : (1:ℝ)/2 ≤ (1+m)/2) (hδ.2.2 j)⟩
  rw [mul_comm (tiltBand m (scale t))]
  apply tilt_pass ht.le (by positivity : 0 ≤ 1+m) (I i) (tiltClock m)
    (lowerCoeff d ((1+m)/2)) (tiltMean m)
    (hv.coordinate_ac i hs le_rfl ht.le).1 (tiltClock_ac m t)
    (by simp [tiltClock,scale]) _ _ (fun _ _ hx => tilt_rule hd hx hm)
  · intro x hx
    have hw : scale x ∈ Icc (0:ℝ) 1 := by
      rcases hx.1.eq_or_lt with e|e
      · simp [← e,scale]
      exact ⟨(scale_range e).1.le,(scale_range e).2.le⟩
    exact ⟨mul_nonneg hw.1 (tilt_range hm hw).1.le,energy_nonneg _ _,
      lowerCoeff_nonneg hd hδ.1 hx.1,
      div_nonneg (by have := sub_nonneg.mpr hw.2; positivity) hw.1⟩
  have hf := hv.smoothed (b := t) hs le_rfl
  have hr := (ae_restrict_iff' measurableSet_Icc).mp (hf.regular_ae ht.le)
  filter_upwards [coordinate_ode hv ht.le hδ hs,hr] with x hx hreg hw hxpos
  have ht' := trace_axis hv hxpos n hδ' (hreg hw)
  have hsu := (scale_range hxpos).1
  have hsum : (∑ j, I j x) ≤ (d:ℝ)*tiltMean m x := by
    unfold tiltMean
    rw [← mul_div_assoc,le_div_iff₀ hsu,mul_comm,he]
    exact ht'
  apply (hx hw i).trans
  refine sub_le_sub (add_le_add (le_refl _) ?_) (le_refl _)
  rw [← hn,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hq]
  unfold I at *
  linarith only [hsum]

#print axioms tilt_physical

end
end Landau.Sharp
