module
public import Sharp.Slide28Finish
public import Sharp.Charge28Lens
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

theorem small (hs : inside t δ) : t ≤ 1/2 := by
  by_contra! he
  have hx := hs.1
  have hy : 15/16 < y (Axial.timeX t) := by unfold y;linarith only [hx]
  have hb := time_product t
  linarith only [hb,hx,mul_lt_mul_of_pos_left hy (by linarith only [he] : 0 < t),he]

theorem range_of_inside (ht : 0 < t) (hs : inside t δ) :
    Range (Axial.timeX t) (δ/Axial.timeX t) := by
  have hx := Axial.timeX_pos ht
  have hd : 0 < δ := lt_trans (by positivity) hs.2.1
  refine ⟨hx,hs.1.le,(div_pos hd hx).le,(div_le_iff₀ hx).mpr ?_⟩
  apply hs.2.2.le.trans_eq
  unfold boundary
  ring

theorem Range.result (h : Range x r) (he : δ = x*r) :
    amount x δ (shift x r) (topH x δ (shift x r))
        (topC x δ (shift x r)) (win x r) (cold x r)+2*shift x r*limit x r ≤
      2*((order 3+2)*x*(y x)^2/unit x) := by
  rw [he]
  exact h.finish

theorem Range.weights (h : Range x r) (he : δ = x*r) (k i : Fin 3) :
    0 ≤ 1/Prompt.weights k (win x r) (cold x r) i-2*heat x δ+(0 : Space 3) i := by
  rw [he]
  exact h.coefficient k i

/-- The exact scalar threshold for this sufficient test. -/
def threshold (t δ : ℝ) := limit (Axial.timeX t) (δ/Axial.timeX t)

theorem linear_threshold (ht : 0 < t) (hδ : 0 ≤ δ) :
    δ/(12*t)+4*δ ≤ threshold t δ := by
  have hx := Axial.timeX_pos ht
  have hu : Axial.timeX t ≤ t := by
    unfold Axial.timeX
    linarith only [Real.add_one_le_exp (-t)]
  have hh : δ/(12*t) ≤ δ/(12*Axial.timeX t) :=
    div_le_div_of_nonneg_left hδ (by positivity) (by linarith only [hu])
  refine (add_le_add hh le_rfl).trans_eq ?_
  unfold threshold limit
  field_simp

#print axioms range_of_inside
#print axioms linear_threshold

end Prompt.Slide

end Dual

end
end Landau.Sharp
