module
public import Sharp.Slide28High
public import Sharp.Slide28Select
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

namespace Prompt.Slide
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

open Landau.Velocity.Walk

theorem bounded_axis :
    ∃ A : ℝ, 0 < A ∧ ∀ ρ : Measure (Space 3), Standard ρ →
      ∀ t : ℝ, 0 < t → t ≤ 1/2 → ∀ (k : Fin 3) (v : Space 3),
        exceptional ρ t k v → |v k| < A := by
  obtain ⟨A,hA,hi⟩ := high_ray (by norm_num : (0:ℝ) < 1/32)
  refine ⟨A,hA,?_⟩
  intro ρ hn t ht hb k v hw
  have hd := hn.diffusivity_nonneg Early.h3 k
  have hh := hw.wins ht hd
  by_contra! he
  apply hh.not_ge
  have hr := Shift.raySize_nonneg k t v
  have hf := hi ρ hn t ht hb k (v k) he _ (Shift.rayUnit_axis k v)
    (Shift.rayUnit_sq _) _ hr
  rw [radial_slope hn ht hb]
  apply (mul_le_mul_of_nonneg_left hf hr).trans
  rw [mul_left_comm,← sq,Shift.raySize_sq k ht v]
  have hx := Axial.timeX_pos ht
  have hu : Axial.timeX t ≤ t := by
    unfold Axial.timeX
    linarith only [Real.add_one_le_exp (-t)]
  have hv := div_le_div_of_nonneg_left (r2_nonneg (Shift.off k v)) hx hu
  apply le_trans _ (le_add_of_nonneg_right hd)
  refine (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 1/32)).trans_eq ?_
  ring

theorem sandwich {Y u : ℝ} (hx : 0 < x) (hd : 0 < δ) (hu : 0 ≤ u)
    (hl : u/(32*x)+δ < Y) (hh : Y^2 ≤ u/x) :
    δ^2*x < u ∧ u < 1024*x := by
  have hs : 0 ≤ u/(32*x) := by positivity
  have he := lt_of_le_of_lt (le_add_of_nonneg_left hs) hl
  have hd' := (sq_lt_sq₀ hd.le (hd.trans he).le).mpr he
  have hu' : δ^2*x < u := (lt_div_iff₀ hx).mp (hd'.trans_le hh)
  refine ⟨hu',?_⟩
  have hlow : u/x/32 < Y := by
    rw [show u/x/32 = u/(32*x) by ring]
    linarith only [hd,hl]
  have hx' : 0 < u/x := div_pos (lt_trans (by positivity) hu') hx
  have hp := (sq_lt_sq₀ (by positivity : 0 ≤ u/x/32) (hd.trans he).le).mpr hlow
  apply (div_lt_iff₀ hx).mp
  by_contra! hq
  nlinarith only [hp,hh,mul_le_mul_of_nonneg_right hq hx'.le]

#print axioms bounded_axis
#print axioms sandwich

end Prompt.Slide

end Dual

end
end Landau.Sharp
