module
public import Sharp.CovRule
public import Sharp.SmoothedAxis
public import Sharp.FullTrace
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


theorem cv_axes {d : ℕ} {ν : Curve d} {m δ t : ℝ} (hv : MomentFlow ν) (ht : 0 < t)
    (hm : m ∈ Icc (0:ℝ) (1/6)) (he : m = 1/order d)
    (hdlt : δ = 0 ∨ δ = 1/6) (n : ℕ)
    (hδ : ∀ i, sourceTemperature ν n i ≤ (d:ℝ)-δ*order d) (i : Fin d) :
    cvClock m δ t * info (flowLog ν (regR n) (regS n) t) i ≤ 1 := by
  let I := fun i x => info (flowLog ν (regR n) (regS n) x) i
  have hd := hv.dim
  have hq := order_pos hd
  have h₀ := hm.1
  have hp : 0 ≤ δ := by rcases hdlt with rfl|rfl <;> norm_num
  have hn : (d:ℝ)/order d=1+m := by rw [he];field_simp;unfold order;ring
  have hs := rescaling_reg n
  apply tilt_pass ht.le (by positivity : 0 ≤ 1+m) (I i) (cvClock m δ)
    (lowerCoeff d δ) (cvTrace m)
    (hv.coordinate_ac i hs le_rfl ht.le).1 (cv_clock_ac m δ t)
    (by simp [cvClock,scale]) _ _ (fun _ _ hx => cv_clock_rule hd hx hm hdlt)
  · intro x hx
    have hw : scale x ∈ Icc (0:ℝ) 1 := by
      rcases hx.1.eq_or_lt with e|e
      · simp [← e,scale]
      exact ⟨(scale_range e).1.le,(scale_range e).2.le⟩
    have ha := cv_den_pos hw.2
    have hb := cv_num_pos hm hp hw
    have hu := sub_nonneg.mpr hw.2
    have hx' := hw.1
    exact ⟨by unfold cvClock; positivity,energy_nonneg _ _,
      lowerCoeff_nonneg hd hp hx.1,by unfold cvTrace cvMean; positivity⟩
  have hf := hv.smoothed (b := t) hs le_rfl
  have hr := (ae_restrict_iff' measurableSet_Icc).mp (hf.regular_ae ht.le)
  filter_upwards [smoothed_axis hv ht.le n hδ,hr] with x hx hreg hw hxpos
  have ht' := full_trace hv hxpos n (hreg hw)
  have hsu := (scale_range hxpos).1
  have hsum : (∑ j, I j x) ≤ (d:ℝ)*cvTrace m x := by
    unfold cvTrace cvMean
    rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hsu),mul_comm,he]
    exact ht'
  apply (hx hw i).trans
  refine sub_le_sub (add_le_add (le_refl _) ?_) (le_refl _)
  rw [← hn,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hq]
  unfold I at *
  linarith only [hsum]


end
end Landau.Sharp
