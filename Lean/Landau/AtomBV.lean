module

public import Landau.AtomProfile

@[expose] public section

/-! Chain rule and bounded variation estimates after diagonal rescaling. -/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 360000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}


variable {f : Space d → ℝ} {B r s : ℝ}

theorem derivative_from (μ : Measure (Space d)) (z : Space d) (h : ℝ) (hf : ContDiff ℝ ∞ f)
    (i : Fin d) (x : Space d) :
    D i (f ∘ fromAtom μ z h) x = width μ h i * D i f (fromAtom μ z h x) := by
  let L := (diagonalMap μ h).toContinuousLinearMap
  have hL : HasFDerivAt (fromAtom μ z h) L x := by
    rw [show fromAtom μ z h = fun v => z + L v by unfold fromAtom; rw [diagonal_eq]; rfl]
    exact (L.hasFDerivAt).const_add z
  have he : L (e i) = width μ h i • e i := by
    simpa only [one_smul,mul_one,diagonal_eq] using! stretch_basis μ h 1 i
  rw [D,((hf.differentiable (by simp) _).hasFDerivAt.comp x hL).fderiv,
    ContinuousLinearMap.comp_apply,he,map_smul,smul_eq_mul]
  rfl

theorem derivative_profile (μ : Measure (Space d)) (z : Space d) (h : ℝ) (hf : ContDiff ℝ ∞ f)
    (i : Fin d) : D i (profile μ z h f) = profile μ z h (fun y => width μ h i * D i f y) := by
  funext x
  change D i (fun y => jac μ h * (f ∘ fromAtom μ z h) y) x = _
  rw [D_mul i x contDiff_const (hf.comp (fromAtom_smooth μ z h)),D_const,zero_mul,zero_add,
    derivative_from _ _ _ hf]
  rfl

theorem scaled_score_bound (hs : Standard μ) (r : ℝ) (hp : 0 < s) (i : Fin d)
    (a : ℝ) (hb : a^2 * info (logMix μ r s) i ≤ B) :
    Integrable (fun y => a * D i (mix μ r s) y) ∧
      (∫ y, |a * D i (mix μ r s) y|) ≤ 1 + B := by
  let _ := hs.prob
  let _ := prob_logMix μ r hp
  let u := logMix μ r s
  have hu := hs.prepared_mix r hp
  have he : D i (mix μ r s) = fun x => Real.exp (u x) * D i u x := by
    rw [← densityOf_logMix (μ := μ) r hp]
    exact funext fun x => D_exp i x hu.smooth
  have hw := ((Mean.const (μ := law u) 1).add
    ((mean_pair (hu.score i) (hu.score i)).scale (a^2))).to_volume hu.smooth.continuous
  have hx (x : Space d) : |Real.exp (u x) * (a * D i u x)| ≤
      Real.exp (u x) * (1 + a^2*(D i u x * D i u x)) := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (a*D i u x+1)],
      by nlinarith [sq_nonneg (a*D i u x-1)]⟩
  have hi := hw.integrable.mono'
    (hu.smooth.continuous.rexp.mul (continuous_const.mul
      (smooth_D i hu.smooth).continuous)).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hx x)
  simp only [he,mul_left_comm a (Real.exp _)]
  refine ⟨hi,(integral_mono hi.abs hw.integrable hx).trans ?_⟩
  rw [hw.value]
  exact add_le_add le_rfl hb

theorem profile_integrable (μ : Measure (Space d)) (z : Space d) (hh : 0 < h)
    (hi : Integrable f) : Integrable (profile μ z h f) := integrable_scale μ z hh hi

theorem profile_abs (μ : Measure (Space d)) (z : Space d) (hh : 0 < h)
    (f : Space d → ℝ) : (∫ x, |profile μ z h f x|) = ∫ y, |f y| := by
  simp only [profile,abs_mul,abs_of_pos (jac_pos μ hh)]
  exact integral_scale μ z hh (fun y => |f y|)

theorem profile_bv {m : Measure (Space d)} (hs : Standard m) (r : ℝ) (hp : 0 < s)
    (hh : 0 < h) (hb : ∀ i, width μ h i ^ 2 * info (logMix m r s) i ≤ B)
    (z : Space d) : BVBound (profile μ z h (mix m r s)) (1+B) := by
  let _ := hs.prob
  have hf := smooth_mix (μ := m) r hp
  refine ⟨profile_density _ _ hh (density_mix r hp),?_,?_,?_,?_⟩
  · unfold profile
    fun_prop
  · rw [profile_mass _ _ hh]
    exact (mean_mix m r hp).value.le
  · intro i
    rw [derivative_profile _ _ _ hf]
    exact profile_integrable μ z hh (f := fun x => width μ h i * D i (mix m r s) x)
      (scaled_score_bound hs r hp i (width μ h i) (hb i)).1
  · intro i
    rw [derivative_profile _ _ _ hf]
    rw [profile_abs μ z hh]
    exact (scaled_score_bound hs r hp i (width μ h i) (hb i)).2

end
end Landau.Velocity.Atom
