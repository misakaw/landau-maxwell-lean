module
public import Sharp.MomentLaw28Time
@[expose] public section

namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Atom MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option linter.style.haveILetI false

namespace MomentLaw28

variable {d : ℕ} [NeZero d] {μ : Measure (Space d)} {z : Space d}

def growingRadius (z : Space d) (n : ℕ) : ℝ := (n:ℝ) + r2 z + 1

omit [NeZero d] in
theorem growingRadius_pos (z : Space d) (n : ℕ) : 0 < growingRadius z n := by
  dsimp [growingRadius]
  have hr2 : 0 ≤ r2 z := r2_nonneg z
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  nlinarith

omit [NeZero d] in
theorem growingRadius_ge_start (z : Space d) (n : ℕ) : r2 z ≤ growingRadius z n := by
  dsimp [growingRadius]
  linarith [Nat.cast_nonneg (α := ℝ) n]

omit [NeZero d] in
theorem growingRadius_tendsto (z : Space d) :
    Tendsto (growingRadius z) atTop atTop := by
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := tendsto_atTop_add_const_right atTop (r2 z + 1) hnat
  have heq : growingRadius z = fun n : ℕ => (n:ℝ)+(r2 z+1) := by
    funext n
    dsimp [growingRadius]
    ring
  rw [heq]
  exact h

theorem expSquare_integrable {t : ℝ} (hd : 2 ≤ d) (hμ : Standard μ)
    (ht : 0 ≤ t) :
    Integrable (fun x : Space d => Real.exp ((1/4:ℝ)*r2 x)) (tagLaw μ z 1 t) := by
  let ν : Measure (Space d) := tagLaw μ z 1 t
  let fseq : ℕ → Space d → ℝ := fun n x =>
    cappedExp (1/4:ℝ) (growingRadius z n) (r2 x)
  let f : Space d → ℝ := fun x => Real.exp ((1/4:ℝ)*r2 x)
  let B : ℝ := Real.exp (4*(d:ℝ)*(1/4:ℝ)*t) * Real.exp ((1/4:ℝ)*r2 z)
  have hp : IsProbabilityMeasure ν := HighLaw28.tagLaw_linear hd μ z hμ |>.prob t ht
  letI : IsProbabilityMeasure ν := hp
  have hconvPoint : ∀ x, Tendsto (fun n => fseq n x) atTop (𝓝 (f x)) := by
    intro x
    have hlarge : ∀ᶠ n in atTop, r2 x ≤ growingRadius z n :=
      (growingRadius_tendsto z).eventually_ge_atTop (r2 x)
    have heq : (fun n => fseq n x) =ᶠ[atTop] fun _ : ℕ => f x := by
      filter_upwards [hlarge] with n hn
      have hinner := cappedExp_eq_exp_on_inner (η := (1/4:ℝ))
        (R := growingRadius z n) (growingRadius_pos z n)
        (r2_nonneg x) hn
      simpa [fseq,f] using hinner
    exact tendsto_const_nhds.congr' heq.symm
  have hconv : ∀ᵐ x ∂ν, Tendsto (fun n => fseq n x) atTop (𝓝 (f x)) :=
    ae_of_all _ hconvPoint
  have hfi (n : ℕ) : Integrable (fseq n) ν := by
    dsimp [fseq]
    exact cappedExp_integrable (growingRadius_pos z n) (by norm_num) ν
  have hmeas (n : ℕ) : AEStronglyMeasurable (fseq n) ν := (hfi n).aestronglyMeasurable
  have hnonneg (n : ℕ) (x : Space d) : 0 ≤ fseq n x := by
    have h := (cappedExp_bounds (η := (1/4:ℝ))
      (R := growingRadius z n) (growingRadius_pos z n) (by norm_num) x).1
    simpa [fseq] using (le_trans (by norm_num : (0:ℝ) ≤ 1) h)
  have hIntBound (n : ℕ) : ∫ x, fseq n x ∂ν ≤ B := by
    have hcap := capMoment_bound (μ := μ) (z := z) (η := (1/4:ℝ))
      (R := growingRadius z n) (t := t) hd (growingRadius_pos z n)
      (by norm_num) (by norm_num) (growingRadius_ge_start z n) hμ ht
    have hEq := capMoment_eq_integral (μ := μ) (z := z) (η := (1/4:ℝ))
      (R := growingRadius z n) (t := t) hd (growingRadius_pos z n)
      (by norm_num) hμ ht
    calc
      ∫ x, fseq n x ∂ν = capMoment (μ := μ) (z := z) (1/4:ℝ) (growingRadius z n) t := by
        simpa [fseq,ν] using hEq.symm
      _ ≤ B := by simpa [B] using hcap
  have hEnormBound (n : ℕ) :
      ∫⁻ x, ‖fseq n x‖ₑ ∂ν ≤ ENNReal.ofReal B := by
    have hEq : ∫⁻ x, ‖fseq n x‖ₑ ∂ν = ENNReal.ofReal (∫ x, fseq n x ∂ν) := by
      calc
        ∫⁻ x, ‖fseq n x‖ₑ ∂ν =
            ∫⁻ x, ENNReal.ofReal (fseq n x) ∂ν := by
              apply lintegral_congr_ae
              exact ae_of_all _ fun x => Real.eNorm_eq_ofReal (hnonneg n x)
        _ = ENNReal.ofReal (∫ x, fseq n x ∂ν) :=
          (ofReal_integral_eq_lintegral_ofReal (hfi n)
            (ae_of_all _ (hnonneg n))).symm
    rw [hEq]
    exact ENNReal.ofReal_le_ofReal (hIntBound n)
  have hliminf : liminf (fun n => ∫⁻ x, ‖fseq n x‖ₑ ∂ν) atTop ≤ ENNReal.ofReal B :=
    liminf_le_of_frequently_le' (Frequently.of_forall hEnormBound)
  have hliminfTop : liminf (fun n => ∫⁻ x, ‖fseq n x‖ₑ ∂ν) atTop ≠ (∞:ENNReal) := by
    exact ne_of_lt (lt_of_le_of_lt hliminf ENNReal.ofReal_lt_top)
  have hFatou : ∫⁻ x, ‖f x‖ₑ ∂ν ≤
      liminf (fun n => ∫⁻ x, ‖fseq n x‖ₑ ∂ν) atTop := by
    calc
      ∫⁻ x, ‖f x‖ₑ ∂ν = ∫⁻ x, Filter.liminf (fun n => ‖fseq n x‖ₑ) atTop ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [hconv] with x hx
        exact hx.eNorm.liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ‖fseq n x‖ₑ ∂ν) atTop :=
        MeasureTheory.lintegral_liminf_le' (fun n => (hmeas n).aemeasurable.eNorm)
  have hfinite : HasFiniteIntegral f ν := by
    rw [hasFiniteIntegral_iff_eNorm]
    exact lt_of_le_of_lt hFatou (lt_of_le_of_lt hliminf ENNReal.ofReal_lt_top)
  have hresult : Integrable f ν := ⟨
    (Real.continuous_exp.comp (continuous_const.mul smooth_r2.continuous)).aestronglyMeasurable,
    hfinite⟩
  simpa [f,ν] using hresult

theorem linearExp_integrable {t a : ℝ} (hd : 2 ≤ d) (hμ : Standard μ)
    (ht : 0 ≤ t) :
    Integrable (fun x : Space d => Real.exp (a*‖x‖)) (tagLaw μ z 1 t) := by
  let ν : Measure (Space d) := tagLaw μ z 1 t
  have hp : IsProbabilityMeasure ν := HighLaw28.tagLaw_linear hd μ z hμ |>.prob t ht
  letI : IsProbabilityMeasure ν := hp
  have hsq : Integrable (fun x : Space d => Real.exp ((1/4:ℝ)*r2 x)) ν :=
    expSquare_integrable hd hμ ht
  by_cases ha : 0 ≤ a
  · have hbound (x : Space d) :
        ‖Real.exp (a*‖x‖)‖ ≤ Real.exp (a^2)*Real.exp ((1/4:ℝ)*r2 x) := by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
      have hYoung : a*‖x‖ ≤ (1/4:ℝ)*r2 x + a^2 := by
        have hsq' := sq_nonneg (‖x‖/2-a)
        have hnorm : 0 ≤ ‖x‖ := norm_nonneg x
        nlinarith [Walk.norm_sq x,hsq',hnorm]
      calc
        Real.exp (a*‖x‖) ≤ Real.exp ((1/4:ℝ)*r2 x+a^2) :=
          Real.exp_le_exp.mpr hYoung
        _ = Real.exp (a^2)*Real.exp ((1/4:ℝ)*r2 x) := by
          rw [Real.exp_add]
          ring
    exact (hsq.const_mul (Real.exp (a^2))).mono'
      (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable
      (ae_of_all _ hbound)
  · have ha' : a ≤ 0 := le_of_not_ge ha
    have hbound (x : Space d) : ‖Real.exp (a*‖x‖)‖ ≤ (1:ℝ) := by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg ha' (norm_nonneg x)
    exact (integrable_const (1:ℝ)).mono'
      (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable
      (ae_of_all _ hbound)

end MomentLaw28
end
end Landau.Sharp
