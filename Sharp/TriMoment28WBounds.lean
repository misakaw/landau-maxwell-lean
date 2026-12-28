module
public import Sharp.TriMoment28Restore
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Rotation


def coldLoss (q : ℝ) := q^4*(1-q^6)/3
def meanFactor (h : ℝ) := rho h*((1+rho h)/2)
def poleCoeff (h : ℝ) := rho h^2-(1-rho h^2)/2

theorem rho_mem (hh : h ∈ Icc (0:ℝ) 1) : rho h ∈ Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,pow_le_one₀ (sub_nonneg.mpr hh.2) (sub_le_self _ hh.1)⟩

theorem coeff_ok (hh : h ∈ Icc (0:ℝ) (1/5)) : 0 ≤ poleCoeff h := by
  have hp : (4/5:ℝ)^2 ≤ rho h :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [hh.2]) 2
  unfold poleCoeff
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (4/5)^2) hp 2]

theorem coeff_le (h : ℝ) : poleCoeff h ≤ (1-h)^6 := by
  have hp : 0 ≤ (rho h - 1)^2*(2*rho h + 1) := by
    unfold rho
    positivity
  unfold poleCoeff rho
  unfold rho at hp
  linarith only [hp]

theorem mean_le (h : ℝ) : (1-h)^3 ≤ meanFactor h := by
  unfold meanFactor rho
  linarith only [sq_nonneg (h*(1-h))]

theorem lower_push (q h : ℝ) :
    coldLoss (q*(1-h)) ≤
      rho h^2 * (poleCoeff h*coldLoss q+(1-rho h^2)/2*q^4) := by
  have ht := mul_le_mul_of_nonneg_left (coeff_le h)
    (show 0 ≤ rho h^2*q^10 by positivity)
  unfold coldLoss poleCoeff rho
  unfold poleCoeff rho at ht
  linarith only [ht]

theorem upper_push (hq : q ∈ Ioc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) 1) :
    rho h^2 * (poleCoeff h*(Estimates.width q/2)+(1-rho h^2)/2*q^4) ≤ Estimates.width (q*(1-h))/2 := by
  have hr : rho h^2 ≤ 1 := pow_le_one₀ (rho_mem hh).1 (rho_mem hh).2
  have hq' : q^4 ≤ 1 := pow_le_one₀ hq.1.le hq.2
  have ha := mul_le_mul_of_nonneg_right (show poleCoeff h ≤ 1 by unfold poleCoeff;linarith)
    (show 0 ≤ Estimates.width q / 2 from div_nonneg (sub_nonneg.mpr hq') (by norm_num))
  have hb := mul_le_mul_of_nonneg_left hq' (div_nonneg (sub_nonneg.mpr hr) (by norm_num : (0:ℝ) ≤ 2))
  rw [width_step]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add ha hb) (sq_nonneg (rho h)),
    sq_nonneg (1-rho h^2)]

theorem residual_le (hq : q ∈ Ioc (0:ℝ) 1) :
    q^4 - coldLoss q - (q^3)^2 ≤ Estimates.width q ^ 2 / 4 := by
  have h₁ : q^2 ≤ 1 := pow_le_one₀ hq.1.le hq.2
  have h₂ : q^4 ≤ q^2 := pow_le_pow_of_le_one hq.1.le hq.2 (by decide)
  have hx : 4*q^4*(2+q^2) ≤ 3*(1+q^2)^2 := by
    have hu : 4*q^4 ≤ (1+q^2)^2 := by linarith only [h₁,h₂]
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ 2+q^2 by positivity),
      mul_le_mul_of_nonneg_left h₁ (sq_nonneg (1+q^2))]
  unfold coldLoss Estimates.width
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (1-q^2))]

end Rotation

#print axioms Rotation.lower_push
#print axioms Rotation.upper_push
#print axioms Rotation.residual_le

end
end Landau.Sharp.TriMoment
