module
public import Sharp.Rill29Path
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Calm
variable {d : ℕ}

variable {t b D : ℝ}

def seriesB (b t : ℝ) := 1+b*t+(b*t)^2+(b*t)^3
def seriesL (b t : ℝ) := t*(1+b*t+(b*t)^2)
def seriesD (b t : ℝ) := 1+2*(b*t)+3*(b*t)^2+4*(b*t)^3

theorem geometric (hb : b ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) (1/9))
    (hp : 0 < D) (hd : (1-b*t)*D = 1) :
    |D-seriesB b t| ≤ 2*t^4 ∧
    |t*D-seriesL b t| ≤ 2*t^4 ∧
    |D^2-seriesD b t| ≤ 9*t^4 ∧
    |b*D^2-b*seriesD b t| ≤ 9*t^4 := by
  have hz := mul_nonneg hb.1 ht.1
  have htz : b*t ≤ t := mul_le_of_le_one_left ht.1 hb.2
  have hu := htz.trans ht.2
  have ht₀ := ht.1
  have hD : D ≤ 9/8 := by linarith only [hd,mul_le_mul_of_nonneg_right hu hp.le]
  have hl : 0 ≤ 5-4*(b*t) := by linarith
  have ht₄ := pow_le_pow_left₀ hz htz 4
  have h₁ : D-seriesB b t = D*(b*t)^4 := by
    unfold seriesB
    linear_combination (1+b*t+(b*t)^2+(b*t)^3)*hd
  have h₂ : t*D-seriesL b t = D*(t*(b*t)^3) := by
    unfold seriesL
    linear_combination t*(1+b*t+(b*t)^2)*hd
  have h₃ : D^2-seriesD b t = ((5-4*(b*t))*D^2)*(b*t)^4 := by
    unfold seriesD
    linear_combination ((1-b*t)*D+1)*(1+2*(b*t)+3*(b*t)^2+4*(b*t)^3)*hd
  have h₄ : |D^2-seriesD b t| ≤ 9*t^4 := by
    rw [h₃,abs_of_nonneg (by positivity)]
    refine mul_le_mul ?_ ht₄ (by positivity) (by norm_num)
    have hsq := pow_le_pow_left₀ hp.le hD 2
    linarith only [hsq,mul_nonneg hz (sq_nonneg D)]
  refine ⟨?_,?_,h₄,?_⟩
  · rw [h₁,abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith) ht₄ (by positivity) (by norm_num)
  · rw [h₂,abs_of_nonneg (by positivity)]
    have hc : t*(b*t)^3 ≤ t^4 := by
      rw [show t^4 = t*t^3 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz htz 3) ht₀
    exact mul_le_mul (by linarith) hc (by positivity) (by norm_num)
  rw [← mul_sub,abs_mul,abs_of_nonneg hb.1]
  exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hb.2) h₄

#print axioms geometric

end Calm
end
end Landau.Sharp
