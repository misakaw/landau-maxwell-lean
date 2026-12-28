module
public import Sharp.Coupon28Exposure
public import Sharp.Beam28Gate
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

namespace Vicinity

def heatPrice (c M x N : ℝ) := (c*M+x*N)^2 / (2*M)

theorem clock_le (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 ≤ t) (i : Fin d) :
    Axial.timeX t ≤ prescribed μ t i := by
  have hq := order_pos hd
  have hr : 1 ≤ relaxationRate d := by
    rw [rel_eq hd]
    unfold Axial.n
    linarith only [show 0 < 1/order d by positivity]
  have hR : thermalFactor d t ≤ Real.exp (-t) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hr ht])
  unfold prescribed Axial.timeX
  linarith only [hR,mul_nonneg (thermalFactor_pos d t).le (hs.diffusivity_nonneg hd i)]

theorem heat_le {c M x N : ℝ} (hx : 0 ≤ x) (hm : x ≤ M) :
    heatPrice c M x N ≤ (c^2 + N^2)*M := by
  rcases (hx.trans hm).eq_or_lt with h|h
  · subst M; simp [heatPrice]
  rw [heatPrice,div_le_iff₀ (by positivity)]
  have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hm 2) (sq_nonneg N)
  linear_combination 2*ha + sq_nonneg (c*M-x*N)

variable {α : Type*} {l : Filter α}
  {C P X N : α → ℝ} {c p x y : ℝ}

theorem heat_limit (hc : Tendsto C l (𝓝 c)) (hp : Tendsto P l (𝓝 p))
    (hx : Tendsto X l (𝓝 x)) (hn : Tendsto N l (𝓝 y))
    (h : ∀ᶠ a in l, 0 ≤ X a ∧ X a ≤ P a) :
    Tendsto (fun a => heatPrice (C a) (P a) (X a) (N a)) l (𝓝 (heatPrice c p x y)) := by
  by_cases he : p=0
  · subst p
    have hz : heatPrice c 0 x y = 0 := by simp [heatPrice]
    rw [hz]
    have hh := ((hc.pow 2).add (hn.pow 2)).mul hp
    rw [mul_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
    · filter_upwards [h] with a ha
      exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (ha.1.trans ha.2))
    filter_upwards [h] with a ha
    exact heat_le ha.1 ha.2
  exact (((hc.mul hp).add (hx.mul hn)).pow 2).div
    (tendsto_const_nhds.mul hp) (mul_ne_zero (by norm_num) he)

#print axioms heat_limit

end Vicinity

end Dual

end
end Landau.Sharp
