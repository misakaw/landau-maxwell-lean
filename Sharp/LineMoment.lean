module
public import Sharp.NoiseFamily
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000



theorem log_moment_bound {x L z : ℝ} (hx : 0 < x) (hL : x ≤ L) :
    |x*Real.log x| ≤ L*x+z^2*x+Real.exp (-1*z^2) := by
  have h := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-1*z^2)) hx)
  rw [Real.log_div (Real.exp_pos _).ne' hx.ne',Real.log_exp] at h
  have hh := mul_le_mul_of_nonneg_right h hx.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hx.ne'] at hh
  have hl := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hx) hx.le
  have h₀ := hx.trans_le hL
  apply abs_le.mpr
  constructor
  · linarith only [hh,hx,mul_pos h₀ hx]
  linarith only [hl,mul_le_mul_of_nonneg_right hL hx.le,hx,
    mul_nonneg (sq_nonneg z) hx.le,Real.exp_pos (-1*z^2)]

def gaussMass := ∫ z : ℝ, Real.exp (-1*z^2)

theorem entropy_moment {f : ℝ → ℝ} {L : ℝ} (hm : Measurable f)
    (hp : ∀ x, 0 < f x) (hb : ∀ x, f x ≤ L) (hf : Integrable f)
    (hu : (∫ x, f x) = 1) (hi : Integrable (fun x => x^2*f x)) :
    EntropyDensity f ∧ |lineEntropy f| ≤ L + (∫ x, x^2*f x) + gaussMass := by
  let F := fun x => L*f x+x^2*f x+Real.exp (-1*x^2)
  have he : Integrable (fun x : ℝ => Real.exp (-1*x^2)) :=
    integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)
  have hF : Integrable F := ((hf.const_mul L).add hi).add he
  have hd (x) : ‖lineEnergy f x‖ ≤ F x := by
    rw [Real.norm_eq_abs]
    exact log_moment_bound (hp x) (hb x)
  have hs : Measurable (lineEnergy f) := hm.mul (Real.measurable_log.comp hm)
  have ha : Integrable (lineEnergy f) := hF.mono' hs.aestronglyMeasurable (ae_of_all _ hd)
  refine ⟨⟨hm,hp,⟨L,hb⟩,ha⟩,?_⟩
  rw [lineEntropy,abs_neg,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono ha.norm hF hd).trans
  unfold F
  have hI : Integrable (fun x => L*f x+x^2*f x) := (hf.const_mul L).add hi
  rw [integral_add hI he,integral_add (hf.const_mul L) hi,
    integral_const_mul,hu,mul_one]
  exact le_rfl

#print axioms entropy_moment

end
end Landau.Sharp
