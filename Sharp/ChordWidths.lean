module
public import Sharp.ChordBand
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

def driftWidth (d : ℕ) (t : ℝ) := scale t - fisherClock d t

theorem driftWidth_eq (d : ℕ) (t : ℝ) :
    driftWidth d t = (Real.exp (-2*t) - thermalFactor d t)/(1+2/order d) := by
  unfold driftWidth scale fisherClock
  ring

theorem driftWidth_zero (d : ℕ) : driftWidth d 0 = 0 := by
  simp [driftWidth,scale,fisherClock_zero]

theorem angularWidth_zero (d : ℕ) : angularWidth d 0 = 0 := by
  simp [angularWidth,thermalFactor]

theorem band_expansion (d : ℕ) (a t : ℝ) :
    bandClock d a t = fisherClock d t + a * driftWidth d t := by
  unfold driftWidth scale bandClock
  ring

theorem drift_ode (hd : 2 ≤ d) (t : ℝ) :
    HasDerivAt (driftWidth d) (2*thermalFactor d t-2*driftWidth d t) t := by
  apply ((scale_ode t).sub (fisherClock_hasDerivAt hd t)).congr_deriv
  unfold driftWidth
  ring

theorem positive_forcing {f g : ℝ → ℝ} {L : ℝ} (ht : 0 ≤ t) (hz : f 0 = 0)
    (hf : ∀ s, HasDerivAt f (g s-L*f s) s)
    (hg : ∀ s, 0 ≤ s → 0 ≤ g s) : 0 ≤ f t := by
  rcases ht.eq_or_lt with he|he
  · rw [← he,hz]
  let F := fun s => Real.exp (L*s)*f s
  let G := fun s => Real.exp (L*s)*g s
  have h (s : ℝ) : HasDerivAt F (G s) s := by
    apply ((((hasDerivAt_id' s).const_mul L).exp).mul (hf s)).congr_deriv
    unfold G
    ring
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun s => (h s).continuousAt
  obtain ⟨u,hu,he'⟩ := exists_hasDerivAt_eq_slope F G he hc.continuousOn (fun s _ => h s)
  have hp : 0 ≤ G u := mul_nonneg (Real.exp_pos _).le (hg u hu.1.le)
  rw [he',sub_zero] at hp
  simp only [F,hz,mul_zero,sub_zero] at hp
  rw [le_div_iff₀ he,zero_mul] at hp
  exact (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).mp hp

theorem angular_nonneg (hd : 2 ≤ d) (ht : 0 ≤ t) : 0 ≤ angularWidth d t :=
  positive_forcing (g := fun s => 2*thermalFactor d s) ht (angularWidth_zero d)
    (angular_width_ode hd) (fun _ _ => mul_nonneg (by norm_num) (thermalFactor_pos _ _).le)

theorem angular_bound (hd : 2 ≤ d) (ht : 0 ≤ t) :
    relaxationRate d / 2 * angularWidth d t ≤ 1-thermalFactor d t := by
  let f := fun s => 1-thermalFactor d s - relaxationRate d / 2 * angularWidth d s
  let g := fun s => relaxationRate d/2 * damp d * angularWidth d s
  have h (s : ℝ) : HasDerivAt f (g s-0*f s) s := by
    have he := (((hasDerivAt_id' s).const_mul (-relaxationRate d)).exp).const_sub 1
    apply (he.sub ((angular_width_ode hd s).const_mul (relaxationRate d/2))).congr_deriv
    simp only [zero_mul,sub_zero,g,thermalFactor]
    ring
  exact sub_nonneg.mp (positive_forcing (f := f) (g := g) (L := 0) ht
    (by simp [f,thermalFactor,angularWidth_zero]) h
    (fun s hs => mul_nonneg (mul_nonneg (div_nonneg (relaxationRate_pos hd).le
      (by norm_num)) (damp_pos hd).le) (angular_nonneg hd hs)))

theorem angular_gap (hd : 2 ≤ d) (ht : 0 ≤ t) :
    0 ≤ driftWidth d t - angularWidth d t ∧
    driftWidth d t - angularWidth d t ≤ fisherClock d t / 2 := by
  have hd' : damp d-2 = relaxationRate d/2 := by
    have := order_pos hd
    unfold damp relaxationRate
    field_simp
    unfold order
    ring
  let f := fun s => driftWidth d s - angularWidth d s
  let g := fun s => relaxationRate d/2 * angularWidth d s
  have hz : f 0 = 0 := by simp [f,driftWidth_zero,angularWidth_zero]
  have he (s : ℝ) : HasDerivAt f (g s - 2*f s) s := by
    apply ((drift_ode hd s).sub (angular_width_ode hd s)).congr_deriv
    unfold g f
    linear_combination angularWidth d s * hd'
  refine ⟨positive_forcing (f := f) (g := g) (L := 2) ht hz he (fun s hs => mul_nonneg
    (div_nonneg (relaxationRate_pos hd).le (by norm_num)) (angular_nonneg hd hs)), ?_⟩
  let u := fun s => fisherClock d s/2 - f s
  have hu (s : ℝ) : HasDerivAt u (1-thermalFactor d s-g s - 2*u s) s := by
    apply (((fisherClock_hasDerivAt hd s).div_const 2).sub (he s)).congr_deriv
    unfold u
    ring
  exact sub_nonneg.mp (positive_forcing (f := u) (L := 2) (g := fun s => 1-thermalFactor d s-g s) ht
    (by simp [u,fisherClock_zero,hz]) hu (fun _ hs => sub_nonneg.mpr (angular_bound hd hs)))

#print axioms angular_gap

end Chord

end
end Landau.Sharp
