module
public import Sharp.PlaneProof28
public import Sharp.ShiftVelocity28
public import Sharp.ScaleCov28Formula
public import Sharp.PeakHeat28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open Landau.Dynamics Landau.Velocity.Atom
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

namespace PlanePoint

theorem section_square_sum (E : Experiment 2) (η : Measure (Space 2))
    (hs : Standard η) {t : ℝ} (ht : 0 < t) (z : Space 2) :
    (∑ i : Fin 2, ∫ w, (Shift.sectionResidual E η t i w z)^2 ∂E.P) =
      Real.exp (-2*t) * scale t * r2 z := by
  have hrate : clockRate t t = 2*t := by
    unfold clockRate
    rw [Real.mul_self_sqrt ht.le]
    ring
  have haxis : clockAxisRate 2 t t = 6*t := by
    unfold clockAxisRate
    rw [Real.mul_self_sqrt ht.le]
    simp [order]
    ring
  have hmoment (i : Fin 2) :
      ∫ w, (Shift.sectionResidual E η t i w z)^2 ∂E.P =
        ((Real.exp (-clockRate t t) - Real.exp (-clockAxisRate 2 t t))/2) * r2 z +
          (Real.exp (-clockAxisRate 2 t t) - Real.exp (-2*t)*Real.exp (-2*t)) * z i^2 := by
    have h := Shift.sectionResidual_mean E (by omega) hs z i t t ht ht
    convert h.value using 1
    norm_num [pow_two]
  have hexp : Real.exp (-2*t) * Real.exp (-2*t) = Real.exp (-4*t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexpsq : Real.exp (-2*t)^2 = Real.exp (-4*t) := by
    calc
      Real.exp (-2*t)^2 = Real.exp (-2*t) * Real.exp (-2*t) := by ring
      _ = Real.exp (-4*t) := hexp
  rw [Fin.sum_univ_two, hmoment 0, hmoment 1, hrate, haxis, hexp]
  simp only [r2, Fin.sum_univ_two]
  unfold scale
  rw [← hexpsq]
  ring_nf

theorem dilation_deriv_sq_le (η : Measure (Space 2)) (hs : Standard η)
    (j : Fin 2) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) (v : Space 2) :
    (deriv (Shift.dilation η j t v) 1)^2 ≤
      2 * r2 (Shift.off j v) / scale t := by
  obtain ⟨E, _, _, _⟩ := universal_realization (d := 2) (by omega)
  let β : ℝ := bandClock 2 0 t
  let z : Space 2 := Shift.off j v
  let x : Space 2 := v j • e j
  let ρ : Measure (Space 2) := tagResidualCurve η 0 v t
  let u : Space 2 → ℝ := logMix ρ 1 β
  let X : Records 2 → Space 2 := Shift.clockRay E η t x z 1
  let V : Records 2 → Space 2 := Shift.clockRayVelocity E η t z
  have hscale : 0 < scale t := (scale_range ht).1
  have hβ : 0 < β := by
    dsimp [β]
    exact bandClock_pos_of_pos (d := 2) (by omega) (by norm_num) (by norm_num) ht
  have hsplit : x + z = v := by
    dsimp [x, z]
    simp [Shift.off]
  have hlin : LinearLaw (tagResidual η 0) (tagResidualCurve η 0 v) := by
    apply tagResidualSystem_linear_solution hs (by omega) (by norm_num)
    intro i
    exact hs.diffusivity_nonneg (by omega) i
  letI : IsProbabilityMeasure ρ := hlin.prob t ht.le
  letI : IsProbabilityMeasure (law u) := prob_logMix ρ 1 hβ
  have hprep : Prepared u := (hlin.second t ht.le).prepared_mix_general 1 hβ
  have hpres : MeasurePreserving X E.P (law u) := by
    have h := Shift.clockRay_preserving E (by omega) hs ht x z 1
    simpa [X, u, ρ, β, x, z, hsplit] using h
  have hderiv : deriv (Shift.dilation η j t v) 1 = workPair E.P u X V := by
    have h := Shift.dilation_score E (by omega) hs ht ht' v j 1 (by norm_num)
    simpa [Shift.dilation, X, V, u, ρ, β, x, z, hsplit] using h
  have hscoreMem (i : Fin 2) : MemLp (fun w : Records 2 => D i u (X w)) 2 E.P :=
    (hprep.score i).comp_measurePreserving hpres
  have hscoreMean (i : Fin 2) :
      Mean (law u) (info u i) (fun y => (D i u y)^2) :=
    ⟨(hprep.score i).integrable_sq, (energy_eq u (D i u)).symm⟩
  have hscoreSq (i : Fin 2) :
      (∫ w, (D i u (X w))^2 ∂E.P) = info u i :=
    (hscoreMean i).preserving hpres |>.value
  have hinfo (i : Fin 2) : info u i ≤ β⁻¹ := by
    simpa [u] using (hlin.second t ht.le).info_le_inv β hβ i
  have hscoreZero (i : Fin 2) :
      (∫ w, D i u (X w) ∂E.P) = 0 := by
    have h := (tagFields_of_prepared hprep).zero hpres i
    have hv := h.value
    change (∫ w, -D i u (X w) ∂E.P) = 0 at hv
    rw [integral_neg] at hv
    linarith
  have hresMem (i : Fin 2) :
      MemLp (fun w : Records 2 => Shift.sectionResidual E η t i w z) 2 E.P := by
    change MemLp ((fun w : Records 2 =>
      (clockPosition E η t (w,z) - clockPosition E η t (w,0)) i) -
        fun _ : Records 2 => Real.exp (-2*t) * z i) 2 E.P
    exact (Shift.fixed_side_response_mem E (by omega) hs z t ht i).sub
      (memLp_const (Real.exp (-2*t) * z i))
  have htotal :
      (∑ i : Fin 2, ∫ w, (Shift.sectionResidual E η t i w z)^2 ∂E.P) =
        Real.exp (-2*t) * scale t * r2 z :=
    section_square_sum E η hs ht z
  have htotal_nonneg : 0 ≤ Real.exp (-2*t) * scale t * r2 z := by
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (scale_range ht).1.le) (r2_nonneg z)
  have hcoord_sq (i : Fin 2) :
      (∫ w, D i u (X w) * Shift.sectionResidual E η t i w z ∂E.P)^2 ≤
        β⁻¹ * (∫ w, (Shift.sectionResidual E η t i w z)^2 ∂E.P) := by
    have hc := integral_mul_cauchy_schwarz (hscoreMem i) (hresMem i)
    have hi : (∫ w, (D i u (X w))^2 ∂E.P) ≤ β⁻¹ := by
      rw [hscoreSq i]
      exact hinfo i
    have ha : Real.sqrt (∫ w, (D i u (X w))^2 ∂E.P) ≤ Real.sqrt β⁻¹ :=
      Real.sqrt_le_sqrt hi
    have hupper :
        |∫ w, D i u (X w) * Shift.sectionResidual E η t i w z ∂E.P| ≤
          Real.sqrt β⁻¹ *
            Real.sqrt (∫ w, (Shift.sectionResidual E η t i w z)^2 ∂E.P) := by
      calc
        |∫ w, D i u (X w) * Shift.sectionResidual E η t i w z ∂E.P| ≤
          Real.sqrt (∫ w, (D i u (X w))^2 ∂E.P) *
              Real.sqrt (∫ w, (Shift.sectionResidual E η t i w z)^2 ∂E.P) := hc
        _ ≤ Real.sqrt β⁻¹ *
            Real.sqrt (∫ w, (Shift.sectionResidual E η t i w z)^2 ∂E.P) :=
          mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)
    have hsqrt :
        (Real.sqrt β⁻¹ *
          Real.sqrt (∫ w, (Shift.sectionResidual E η t i w z)^2 ∂E.P))^2 =
          β⁻¹ * (∫ w, (Shift.sectionResidual E η t i w z)^2 ∂E.P) := by
      calc
        _ = (Real.sqrt β⁻¹)^2 *
            (Real.sqrt (∫ w, (Shift.sectionResidual E η t i w z)^2 ∂E.P))^2 := by ring
        _ = _ := by
          rw [Real.sq_sqrt (inv_nonneg.mpr hβ.le),
            Real.sq_sqrt (integral_nonneg fun w => sq_nonneg _)]
    calc
      _ = |∫ w, D i u (X w) * Shift.sectionResidual E η t i w z ∂E.P|^2 := by rw [sq_abs]
      _ ≤ (Real.sqrt β⁻¹ *
          Real.sqrt (∫ w, (Shift.sectionResidual E η t i w z)^2 ∂E.P))^2 :=
        (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _))).mpr hupper
      _ = _ := hsqrt
  have hwork : workPair E.P u X V =
      ∑ i : Fin 2, ∫ w, D i u (X w) * Shift.sectionResidual E η t i w z ∂E.P := by
    unfold workPair
    apply Finset.sum_congr rfl
    intro i hi
    have hv (w : Records 2) :
        V w i = Shift.sectionResidual E η t i w z + Real.exp (-2*t) * z i := by
      simp [V, Shift.clockRayVelocity, Shift.sectionResidual]
    have hp : Integrable (fun w : Records 2 => D i u (X w) *
        Shift.sectionResidual E η t i w z) E.P := (hscoreMem i).integrable_mul (hresMem i)
    have hc : Integrable (fun w : Records 2 => D i u (X w) *
        (Real.exp (-2*t) * z i)) E.P :=
      (hscoreMem i).integrable_mul (by
        have hconst : MemLp (fun _ : Records 2 => Real.exp (-2*t) * z i) 2 E.P :=
          memLp_const _
        exact hconst)
    calc
      (∫ w, D i u (X w) * V w i ∂E.P) =
          ∫ w, D i u (X w) * Shift.sectionResidual E η t i w z +
            D i u (X w) * (Real.exp (-2*t) * z i) ∂E.P := by
        apply integral_congr_ae
        filter_upwards with w
        rw [hv]
        ring
      _ = (∫ w, D i u (X w) * Shift.sectionResidual E η t i w z ∂E.P) +
          (∫ w, D i u (X w) * (Real.exp (-2*t) * z i) ∂E.P) :=
        integral_add hp hc
      _ = ∫ w, D i u (X w) * Shift.sectionResidual E η t i w z ∂E.P := by
        simp [integral_mul_const, hscoreZero i]
  let w0 : ℝ := ∫ w, D (0 : Fin 2) u (X w) *
    Shift.sectionResidual E η t 0 w z ∂E.P
  let w1 : ℝ := ∫ w, D (1 : Fin 2) u (X w) *
    Shift.sectionResidual E η t 1 w z ∂E.P
  let r0 : ℝ := ∫ w, (Shift.sectionResidual E η t 0 w z)^2 ∂E.P
  let r1 : ℝ := ∫ w, (Shift.sectionResidual E η t 1 w z)^2 ∂E.P
  have hcoord0 : w0^2 ≤ β⁻¹ * r0 := by simpa [w0, r0] using hcoord_sq (0 : Fin 2)
  have hcoord1 : w1^2 ≤ β⁻¹ * r1 := by simpa [w1, r1] using hcoord_sq (1 : Fin 2)
  have hvarsum : r0 + r1 = Real.exp (-2*t) * scale t * r2 z := by
    simpa [r0, r1, Fin.sum_univ_two] using htotal
  have hwork_sq : (workPair E.P u X V)^2 ≤
      2 * β⁻¹ * (Real.exp (-2*t) * scale t * r2 z) := by
    calc
      (workPair E.P u X V)^2 = (w0 + w1)^2 := by
        rw [hwork]
        simp [w0, w1, Fin.sum_univ_two]
      _ ≤ 2 * (w0^2 + w1^2) := by nlinarith [sq_nonneg (w0 - w1)]
      _ ≤ 2 * (β⁻¹ * (r0 + r1)) := by
        have hbi : 0 ≤ β⁻¹ := inv_nonneg.mpr hβ.le
        nlinarith [hcoord0, hcoord1, hbi]
      _ = 2 * β⁻¹ * (Real.exp (-2*t) * scale t * r2 z) := by
        rw [← hvarsum]
        ring
  have hβscale : scale t ^ 2 ≤ β := by
    dsimp [β]
    calc
      scale t ^ 2 = scale t * (scale t + 0 * Real.exp (-2*t)) := by ring
      _ ≤ bandClock 2 0 t :=
        bandClock_lower (d := 2) (by omega) (δ := 0) (by norm_num) (by norm_num) ht.le
  have hu : Real.exp (-2*t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have htotal_le : Real.exp (-2*t) * scale t * r2 z ≤ scale t * r2 z :=
    calc
      Real.exp (-2*t) * scale t * r2 z =
          (Real.exp (-2*t) * scale t) * r2 z := by ring
      _ ≤ scale t * r2 z := by
        simpa using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hu (scale_range ht).1.le) (r2_nonneg z)
  have hInv : β⁻¹ ≤ (scale t ^ 2)⁻¹ :=
    by simpa [one_div] using one_div_le_one_div_of_le (sq_pos_of_pos hscale) hβscale
  have hfinal : β⁻¹ * (Real.exp (-2*t) * scale t * r2 z) ≤ r2 z / scale t := by
    calc
      β⁻¹ * (Real.exp (-2*t) * scale t * r2 z) ≤ β⁻¹ * (scale t * r2 z) :=
        mul_le_mul_of_nonneg_left htotal_le (inv_nonneg.mpr hβ.le)
      _ ≤ (scale t ^ 2)⁻¹ * (scale t * r2 z) :=
        mul_le_mul_of_nonneg_right hInv (mul_nonneg (scale_range ht).1.le (r2_nonneg z))
      _ = r2 z / scale t := by field_simp [hscale.ne']
  calc
    (deriv (Shift.dilation η j t v) 1)^2 = (workPair E.P u X V)^2 := by rw [hderiv]
    _ ≤ 2 * (r2 z / scale t) := by nlinarith [hwork_sq, hfinal]
    _ = 2 * r2 (Shift.off j v) / scale t := by
      simp [z]
      ring

end PlanePoint
end
end Landau.Sharp
