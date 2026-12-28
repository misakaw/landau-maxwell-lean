module
public import Sharp.TangentRotation28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Tangent

open ProbabilityTheory Landau.Velocity.Atom
open scoped NNReal

variable {q : ℕ} {j : Fin (q+1)} {v x : Space (q+1)} {c θ : ℝ}


def horizontal (q : ℕ) (a : ℝ) := Real.sqrt 2 * Real.sqrt (width q a)

theorem horizontal_pos (hq : 0 < q) (a : ℝ) : 0 < horizontal q a := by
  have := width_pos hq a
  unfold horizontal
  positivity

theorem horizontal_sq (hq : 0 < q) (a : ℝ) :
    horizontal q a ^ 2 = 2*width q a := by
  rw [horizontal,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (width_pos hq _).le]

theorem height_sq (hq : 0 < q) : height q ^ 2 = 2*base q/q := by
  have := base_pos hq
  exact Real.sq_sqrt (by positivity)

theorem mix_cold (hq : 0 < q) (a u w : ℝ) :
    Real.sqrt (2*base q)*u + Real.sqrt (2/q)*a*w =
      horizontal q a*(cosMix q a*u+sinMix q a*w) := by
  have hp := width_pos hq a
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2),
    horizontal,cosMix,sinMix]
  field_simp

theorem mix_hot (hq : 0 < q) (a u w : ℝ) :
    -Real.sqrt (2/q)*w +
        a/(q*width q a) * (horizontal q a*(cosMix q a*u+sinMix q a*w)) =
      height q / Real.sqrt (width q a) * (sinMix q a*u - cosMix q a*w) := by
  have hp := width_pos hq a
  have hb := base_pos hq
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2),horizontal,cosMix,sinMix,
    height,Real.sqrt_div (by positivity : 0 ≤ 2*base q),
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hp.le,Real.sq_sqrt hb.le,Real.sq_sqrt hq'.le]
  unfold width
  field_simp
  ring

theorem mix_cart (hq : 0 < q) (hc : 0 ≤ c) (hs : 0 ≤ s) :
    Real.sqrt (2*axial q c s) / height q = Real.sqrt (q*c/base q + 4*q*s) := by
  have hb := base_pos hq
  have hh := height_pos hq
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hn : 0 ≤ 2*axial q c s := by unfold axial; positivity
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,height_sq hq,Real.sq_sqrt hn,Real.sq_sqrt (by positivity),axial]
  field_simp

theorem delta_compensator (hq : 0 < q) (a z : ℝ) :
    a/(q*width q a) * ((horizontal q a*z)^2/2) = a/q*z^2 := by
  rw [mul_pow,horizontal_sq hq]
  have := width_pos hq a
  field_simp

end Tangent

end
end Landau.Sharp
