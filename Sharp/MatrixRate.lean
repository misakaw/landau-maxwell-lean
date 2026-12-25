module
public import Sharp.MatrixBlocks
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
open Landau.Angular
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ}
variable {u : Space d → ℝ} (M : Space d) (q : ℝ)

variable [IsProbabilityMeasure (law u)]

private theorem rate_algebra {d q F J S R V : ℝ} (hd : 0 < d) (hq : 1 ≤ q) (hj : 0 ≤ J)
    (h : ((-2*F)*(-F)-F^2)/d - (J+S)/(2*q^2) ≤
      F + R - (2*q-1)/q*(J/q) - V/2) :
    V/2 + (F-d) + (F-d)^2/d ≤ R + S/(2*q^2) := by
  have h₁ : 0 < q := by linarith
  have ha : 0 ≤ (4*q-3)*d*J := by
    exact mul_nonneg (mul_nonneg (by linarith) hd.le) hj
  field_simp at h ⊢
  linarith only [ha,h]

/-- A differential estimate retaining both the signed directional
source and the spectral spread. The matrix M need not be isotropic. -/
theorem regular_rate (hd : 2 ≤ d) (h : Regular u) (hq : q = (d:ℝ)-1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : ∀ i, 0 < M i)
    (hm : ∀ i, a ≤ M i) (hM : ∀ i, M i ≤ a+b) :
    phi u M q/2 + production u M q + production u M q ^2/(d:ℝ) ≤
      3*((d:ℝ)/q) * (∑ i, (1-M i)*info u i) + q*b*(∑ i, info u i)/(2*q^2) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0:ℝ) < d := by linarith
  have hq₁ : 1 ≤ q := by linarith
  have hq₀ : 0 < q := by linarith
  let F := fisher u M q
  have hj : 0 ≤ Rotation.vMean u := div_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => energy_nonneg _ _) (by norm_num)
  apply rate_algebra hd₀ hq₁ hj
  have hl := ((((mean_trace M q h).scale (-2*F)).sub
    (Mean.const (μ := law u) (F^2))).div (d:ℝ)).sub
    (((mean_area_score h).add ((mean_dot_score h).scale (q*b))).div (2*q^2))
  refine hl.le_of_le (rate_identity M q h hq₀ hq) fun y => ?_
  have ht := fullMatrix_trace (show 0 < d by omega) M y (gradientOf u y)
    (hessMatrix u y) (hess_symm y h.smooth) hq₀ (mul_nonneg hq₀.le hb)
    hp (fun z => diffusion_form M y z hq₀ ha hb hm hM)
  refine le_trans (sub_le_sub_right ?_ _) ht
  apply div_le_div_of_nonneg_right _ hd₀.le
  change -2*F * (fisherMatrix u M q y).trace - F^2 ≤ (fisherMatrix u M q y).trace ^ 2
  linarith only [sq_nonneg (F + (fisherMatrix u M q y).trace)]

theorem isotropic_rate (hd : 2 ≤ d) (h : Regular u) (hm : ∀ i, diffusion u i = 1) :
    Improved.RateBound d u := by
  have h₀ := regular_rate (diffusion u) (order d) hd h rfl
    (a := 1) (b := 0) zero_le_one le_rfl (fun i => by rw [hm]; norm_num)
    (fun i => (hm i).ge) (fun i => by rw [hm,add_zero])
  have he : (∑ i, (1-diffusion u i)*info u i) = 0 := by simp [hm]
  rw [he,mul_zero,mul_zero,zero_mul,zero_div,add_zero] at h₀
  unfold Improved.RateBound
  rw [mul_div_assoc]
  linarith only [h₀]

#print axioms regular_rate
#print axioms isotropic_rate
end
end Landau.Sharp
