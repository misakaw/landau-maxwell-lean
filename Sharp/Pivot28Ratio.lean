module
public import Sharp.Pivot28Reduce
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

namespace Prompt.Pivot
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

variable {σ l : ℝ}

/-- Numerical controls for the time change used inside the remaining region. -/
structure Window (t σ l : ℝ) : Prop where
  time : 0 < t
  pos : 0 < σ
  top : σ ≤ 51/1000
  ratio : t ≤ 21/40*σ
  low : 0 ≤ l
  width : σ*l ≤ 1/200

theorem window (ht : 0 < t) (hs : Boost.inside t δ) :
    Window t (scale t) (δ/scale t) := by
  let u := Axial.timeX t
  have hu : 0 < u := Axial.timeX_pos ht
  have hv : u ≤ 1/39 := hs.1.le
  have hd := lt_trans (show 0 < u^3 by positivity) hs.2.1
  have hσ := scale_pos ht
  refine ⟨ht,hσ,?_,?_,(div_pos hd hσ).le,?_⟩
  · change u*(2-u) ≤ _
    nlinarith only [hv,sq_nonneg (u-1/39)]
  · have hp : t*(1-u) ≤ u := time_product t
    have h₁ : 0 < 1-u := by linarith only [hv]
    have h₂ : 1 ≤ 21/40*(2-u)*(1-u) := by nlinarith only [hv,sq_nonneg u]
    change t ≤ 21/40*(u*(2-u))
    apply (mul_le_mul_iff_left₀ h₁).mp
    nlinarith only [hp,mul_le_mul_of_nonneg_left h₂ hu.le]
  rw [mul_div_cancel₀ _ hσ.ne']
  linarith only [hs.2.2,Boost.ceiling t]

theorem Window.pin (h : Window t σ l) {u : ℝ} (hu : u ∈ Icc 0 σ) :
    199/200 ≤ 1-u*l ∧ 149/150 ≤ 1-4*u*l/3 := by
  have hv := (mul_le_mul_of_nonneg_right hu.2 h.low).trans h.width
  constructor <;> linarith only [hv]

theorem Window.sqrt_le (h : Window t σ l) : Real.sqrt σ ≤ 23/100 := by
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [h.top]⟩

#print axioms window

end Prompt.Pivot

end Dual

end
end Landau.Sharp
