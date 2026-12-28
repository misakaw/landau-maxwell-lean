module
public import Sharp.Slide28TailSpeed
public import Sharp.Slide28Heat
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open Landau.Dynamics Landau.Velocity.Atom
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

namespace Dual
namespace Prompt
namespace Slide

variable {μ₀ : Measure (Space 3)} {t : ℝ}

theorem side_sq (hn : Standard μ₀) (ht : 0 < t) (ht' : t ≤ 1/2)
    (k : Fin 3) (v : Space 3) :
    (deriv (Shift.dilation μ₀ k t v) 1)^2 ≤
      r2 (Shift.off k v) / Axial.timeX t := by
  obtain ⟨E,_,_,_⟩ := universal_realization (d := 3) (by omega)
  let β : ℝ := bandClock 3 0 t
  let z : Space 3 := Shift.off k v
  let x : Space 3 := v k • e k
  let ρ : Measure (Space 3) := tagResidualCurve μ₀ 0 v t
  let u : Space 3 → ℝ := logMix ρ 1 β
  let X : Records 3 → Space 3 := Shift.clockRay E μ₀ t x z 1
  let V : Records 3 → Space 3 := Shift.clockRayVelocity E μ₀ t z
  have hβ : 0 < β := by
    dsimp [β]
    exact bandClock_pos_of_pos (d := 3) (by omega) (by norm_num) (by norm_num) ht
  have hsplit : x+z=v := by
    dsimp [x,z]
    simp [Shift.off]
  have hlin : LinearLaw (tagResidual μ₀ 0) (tagResidualCurve μ₀ 0 v) := by
    apply tagResidualSystem_linear_solution hn (by omega) (by norm_num)
    intro i
    exact hn.diffusivity_nonneg (by omega) i
  letI : IsProbabilityMeasure ρ := hlin.prob t ht.le
  letI : IsProbabilityMeasure (law u) := prob_logMix ρ 1 hβ
  have hprep : Prepared u := (hlin.second t ht.le).prepared_mix_general 1 hβ
  have hpres : MeasurePreserving X E.P (law u) := by
    have h := Shift.clockRay_preserving E (by omega) hn ht x z 1
    simpa [X,u,ρ,β,x,z,hsplit] using h
  have hderiv : deriv (Shift.dilation μ₀ k t v) 1 = workPair E.P u X V := by
    have h := Shift.dilation_score E (by omega) hn ht ht' v k 1 (by norm_num)
    simpa [Shift.dilation,X,V,u,ρ,β,x,z,hsplit] using h
  have hscoreMem (i : Fin 3) : MemLp (fun w : Records 3 => D i u (X w)) 2 E.P :=
    (hprep.score i).comp_measurePreserving hpres
  have hscoreSq (i : Fin 3) :
      (∫ w : Records 3, (D i u (X w))^2 ∂E.P) = info u i := by
    have hmean : Mean (law u) (info u i) (fun y => (D i u y)^2) :=
      ⟨(hprep.score i).integrable_sq,(energy_eq u (D i u)).symm⟩
    exact (hmean.preserving hpres).value
  have hinfo (i : Fin 3) : info u i ≤ β⁻¹ := by
    simpa [u] using (hlin.second t ht.le).info_le_inv β hβ i
  have hscoreZero (i : Fin 3) :
      (∫ w : Records 3, D i u (X w) ∂E.P) = 0 := by
    have h := (tagFields_of_prepared hprep).zero hpres i
    have hz := h.value
    change (∫ w : Records 3, -D i u (X w) ∂E.P) = 0 at hz
    rw [integral_neg] at hz
    linarith
  have hresMem (i : Fin 3) :
      MemLp (fun w : Records 3 => Shift.sectionResidual E μ₀ t i w z) 2 E.P := by
    change MemLp ((fun w : Records 3 =>
      (clockPosition E μ₀ t (w,z)-clockPosition E μ₀ t (w,0)) i) -
        fun _ : Records 3 => Real.exp (-2*t)*z i) 2 E.P
    exact (Shift.fixed_side_response_mem E (by omega) hn z t ht i).sub
      (memLp_const (Real.exp (-2*t)*z i))
  have hresSum :
      (∑ i : Fin 3, ∫ w : Records 3,
        (Shift.sectionResidual E μ₀ t i w z)^2 ∂E.P) =
        Real.exp (-2*t)*scale t*r2 z := by
    simpa [z] using residual_speed_sq E μ₀ hn ht z
  have hcoord (i : Fin 3) :
      (∫ w : Records 3, D i u (X w)*Shift.sectionResidual E μ₀ t i w z ∂E.P)^2 ≤
        β⁻¹*(∫ w : Records 3, (Shift.sectionResidual E μ₀ t i w z)^2 ∂E.P) := by
    have hc := integral_mul_cauchy_schwarz (hscoreMem i) (hresMem i)
    have hi : (∫ w : Records 3, (D i u (X w))^2 ∂E.P) ≤ β⁻¹ := by
      rw [hscoreSq i]
      exact hinfo i
    have ha : Real.sqrt (∫ w : Records 3, (D i u (X w))^2 ∂E.P) ≤ Real.sqrt β⁻¹ :=
      Real.sqrt_le_sqrt hi
    have hupper :
        |∫ w : Records 3, D i u (X w)*Shift.sectionResidual E μ₀ t i w z ∂E.P| ≤
          Real.sqrt β⁻¹ *
            Real.sqrt (∫ w : Records 3, (Shift.sectionResidual E μ₀ t i w z)^2 ∂E.P) := by
      calc
        |∫ w : Records 3, D i u (X w)*Shift.sectionResidual E μ₀ t i w z ∂E.P| ≤
          Real.sqrt (∫ w : Records 3, (D i u (X w))^2 ∂E.P) *
            Real.sqrt (∫ w : Records 3, (Shift.sectionResidual E μ₀ t i w z)^2 ∂E.P) := hc
        _ ≤ _ := mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)
    have hsqrt :
        (Real.sqrt β⁻¹ *
          Real.sqrt (∫ w : Records 3, (Shift.sectionResidual E μ₀ t i w z)^2 ∂E.P))^2 =
          β⁻¹*(∫ w : Records 3, (Shift.sectionResidual E μ₀ t i w z)^2 ∂E.P) := by
      rw [mul_pow,Real.sq_sqrt (inv_nonneg.mpr hβ.le),
        Real.sq_sqrt (integral_nonneg fun w => sq_nonneg _)]
    calc
      _ = |∫ w : Records 3,
          D i u (X w)*Shift.sectionResidual E μ₀ t i w z ∂E.P|^2 := by rw [sq_abs]
      _ ≤ (Real.sqrt β⁻¹ *
          Real.sqrt (∫ w : Records 3, (Shift.sectionResidual E μ₀ t i w z)^2 ∂E.P))^2 :=
        (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _))).mpr hupper
      _ = _ := hsqrt
  have hwork : workPair E.P u X V =
      ∑ i : Fin 3, ∫ w : Records 3,
        D i u (X w)*Shift.sectionResidual E μ₀ t i w z ∂E.P := by
    unfold workPair
    apply Finset.sum_congr rfl
    intro i hi
    have hvw (w : Records 3) :
        V w i = Shift.sectionResidual E μ₀ t i w z+Real.exp (-2*t)*z i := by
      simp [V,Shift.clockRayVelocity,Shift.sectionResidual]
    have hp : Integrable (fun w : Records 3 =>
        D i u (X w)*Shift.sectionResidual E μ₀ t i w z) E.P :=
      (hscoreMem i).integrable_mul (hresMem i)
    have hc : Integrable (fun w : Records 3 =>
        D i u (X w)*(Real.exp (-2*t)*z i)) E.P :=
      (hscoreMem i).integrable_mul (show
        MemLp (fun _ : Records 3 => Real.exp (-2*t)*z i) 2 E.P from memLp_const _)
    calc
      (∫ w : Records 3, D i u (X w)*V w i ∂E.P) =
          ∫ w : Records 3,
            D i u (X w)*Shift.sectionResidual E μ₀ t i w z+
              D i u (X w)*(Real.exp (-2*t)*z i) ∂E.P := by
        apply integral_congr_ae
        exact ae_of_all _ fun w => by
          change D i u (X w)*V w i = _
          rw [hvw w]
          ring
      _ = (∫ w : Records 3,
          D i u (X w)*Shift.sectionResidual E μ₀ t i w z ∂E.P)+
            ∫ w : Records 3, D i u (X w)*(Real.exp (-2*t)*z i) ∂E.P :=
        integral_add hp hc
      _ = ∫ w : Records 3,
          D i u (X w)*Shift.sectionResidual E μ₀ t i w z ∂E.P := by
        simp [integral_mul_const,hscoreZero i]
  let w : Fin 3 → ℝ := fun i =>
    ∫ p : Records 3, D i u (X p)*Shift.sectionResidual E μ₀ t i p z ∂E.P
  let r : Fin 3 → ℝ := fun i =>
    ∫ p : Records 3, (Shift.sectionResidual E μ₀ t i p z)^2 ∂E.P
  have hcoord' (i : Fin 3) : w i ^ 2 ≤ β⁻¹*r i := by
    simpa [w,r] using hcoord i
  have hworkSq : (workPair E.P u X V)^2 ≤
      3*β⁻¹*(Real.exp (-2*t)*scale t*r2 z) := by
    calc
      (workPair E.P u X V)^2 = (∑ i : Fin 3, w i)^2 := by
        rw [hwork]
      _ ≤ 3*∑ i : Fin 3, w i^2 := by
        simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := w))
      _ ≤ 3*∑ i : Fin 3, β⁻¹*r i := by
        apply mul_le_mul_of_nonneg_left
        · exact Finset.sum_le_sum fun i hi => hcoord' i
        · positivity
      _ = 3*β⁻¹*(Real.exp (-2*t)*scale t*r2 z) := by
        rw [← hresSum]
        calc
          3*∑ i : Fin 3, β⁻¹*r i = ∑ i : Fin 3, (3*β⁻¹)*r i := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring
          _ = 3*β⁻¹*∑ i : Fin 3, r i := by rw [Finset.mul_sum]
  have hside :
      (deriv (Shift.dilation μ₀ k t v) 1)^2 ≤
        r2 z/Axial.timeX t := by
    have hx := Axial.timeX_pos ht
    calc
      (deriv (Shift.dilation μ₀ k t v) 1)^2 = (workPair E.P u X V)^2 := by rw [hderiv]
      _ ≤ 3*β⁻¹*(Real.exp (-2*t)*scale t*r2 z) := hworkSq
      _ = 6*(Real.exp (-2*t)*scale t*r2 z/(2*β)) := by field_simp [hβ.ne']; ring
      _ ≤ 6*(r2 z/(6*Axial.timeX t)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa [β] using speed_allowance ht (r2_nonneg z)
      _ = r2 z/Axial.timeX t := by field_simp [hx.ne']
  simpa [z] using hside

theorem large_side (hn : Standard μ₀) (ht : 0 < t) (ht' : t ≤ 1/2)
    (k : Fin 3) (v : Space 3)
    (hv : 576*Axial.timeX t ≤ r2 (Shift.off k v)) :
    deriv (Shift.dilation μ₀ k t v) 1 ≤
      (1/(24*Axial.timeX t)+2)*r2 (Shift.off k v) := by
  have hx := Axial.timeX_pos ht
  let z : Space 3 := Shift.off k v
  let q : ℝ := r2 z/Axial.timeX t
  have hq : 576 ≤ q := by
    dsimp [q]
    exact (le_div_iff₀ hx).2 (by simpa [z] using hv)
  have hqpos : 0 ≤ q := by linarith
  have hmul : 576*q ≤ q*q := by
    nlinarith [mul_le_mul_of_nonneg_left hq hqpos]
  have hsq : (deriv (Shift.dilation μ₀ k t v) 1)^2 ≤
      (r2 z/(24*Axial.timeX t))^2 := by
    calc
      _ ≤ q := side_sq hn ht ht' k v
      _ ≤ q^2/576 := by rw [le_div_iff₀ (by norm_num : (0:ℝ)<576)]; nlinarith [hmul]
      _ = (r2 z/(24*Axial.timeX t))^2 := by
        dsimp [q]
        field_simp [hx.ne']
        norm_num
  have hrad : 0 ≤ r2 z/(24*Axial.timeX t) :=
    div_nonneg (r2_nonneg z) (mul_nonneg (by norm_num) hx.le)
  have habs : |deriv (Shift.dilation μ₀ k t v) 1| ≤
      r2 z/(24*Axial.timeX t) := by
    apply (sq_le_sq₀ (abs_nonneg _) hrad).mp
    simpa [sq_abs] using hsq
  have hmain : deriv (Shift.dilation μ₀ k t v) 1 ≤
      r2 z/(24*Axial.timeX t) := le_trans (le_abs_self _) habs
  have hupper : r2 z/(24*Axial.timeX t) ≤
      (1/(24*Axial.timeX t)+2)*r2 z := by
    have hz : 0 ≤ r2 z := r2_nonneg z
    calc
      r2 z/(24*Axial.timeX t) = (1/(24*Axial.timeX t))*r2 z := by ring
      _ ≤ (1/(24*Axial.timeX t)+2)*r2 z := by nlinarith [hz]
  calc
    deriv (Shift.dilation μ₀ k t v) 1 ≤ r2 z/(24*Axial.timeX t) := hmain
    _ ≤ (1/(24*Axial.timeX t)+2)*r2 z := hupper

end Slide
end Prompt
end Dual
end
end Landau.Sharp
