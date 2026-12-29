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

variable {t b e : ℝ}

def a (b e : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => a b e k * (e+k*b)/(k+1)

theorem factor_le (hb : |b| ≤ 1) (he : |e| ≤ 1) (k : ℕ) :
    |e+k*b| ≤ k+1 := by
  have hk : (0:ℝ) ≤ k := by positivity
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hk]
  linarith only [he,mul_le_mul_of_nonneg_left hb hk]

theorem a_le (hb : |b| ≤ 1) (he : |e| ≤ 1) (k : ℕ) :
    |a b e (k+1)| ≤ |e| := by
  induction k with
  | zero => simp [a]
  | succ k ih =>
    rw [a,abs_div,abs_mul,abs_of_pos (show 0 < (↑(k+1:ℕ):ℝ)+1 by positivity)]
    exact (div_le_iff₀ (by positivity)).mpr
      (mul_le_mul ih (factor_le hb he _) (by positivity) (by positivity))

def series (b e t : ℝ) :=
  1+e*t+a b e 2*t^2+a b e 3*t^3+a b e 4*t^4+a b e 5*t^5
def slope (b e t : ℝ) :=
  e+2*a b e 2*t+3*a b e 3*t^2+4*a b e 4*t^3+5*a b e 5*t^4

theorem dseries (b e t : ℝ) :
    HasDerivAt (series b e) (slope b e t) t := by
  have h := hasDerivAt_id' t
  have h₁ := (h.const_mul e).const_add 1
  have h₂ := h₁.add ((h.pow 2).const_mul (a b e 2))
  have h₃ := h₂.add ((h.pow 3).const_mul (a b e 3))
  have h₄ := h₃.add ((h.pow 4).const_mul (a b e 4))
  convert h₄.add ((h.pow 5).const_mul (a b e 5)) using 1
  · rfl
  norm_num [slope]
  ring

theorem identity (b e t : ℝ) :
    (1-b*t)*slope b e t-e*series b e t = -((e+5*b)*a b e 5*t^5) := by
  norm_num [series,slope,a]
  ring

theorem drift (hb : |b| ≤ 1) (he : |e| ≤ 1) (ht : 0 ≤ t) :
    |(1-b*t)*slope b e t-e*series b e t| ≤ 6*|e| *t^5 := by
  rw [identity,abs_neg,abs_mul,abs_mul,abs_pow,abs_of_nonneg ht]
  have hh := factor_le hb he 5
  norm_num at hh
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hh (a_le hb he 4) (by positivity) (by norm_num)) (by positivity)

#print axioms drift

end Calm
end
end Landau.Sharp
