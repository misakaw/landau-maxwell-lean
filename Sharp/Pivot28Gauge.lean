module
public import Sharp.Pivot28Data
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

theorem heat_pos (h : Zone x δ) : 0 < heat x δ := by
  have he : bump x δ = 150*δ*Boost.bump x δ := by unfold bump Boost.bump;ring
  have hh : 0 ≤ Boost.bump x δ := by
    have he' : Boost.bump x δ = δ*x*y x/5+(1-δ)*x^2*y x*
        (5+4*y x+3*(y x)^2+2*(y x)^3+(y x)^4)/25 := by
      unfold Boost.bump y
      ring
    have hx := h.pos
    have hy := h.y_pos
    have hd := h.low
    have h1 : 0 < 1-δ := by linarith only [h.top]
    rw [he']
    positivity
  have hd := h.low
  unfold heat
  rw [he]
  exact add_pos_of_pos_of_nonneg h.bounds.2.2.2.2 (by positivity)

def baseGauge (δ : ℝ) : Gauge := ⟨fun s => heat (Axial.timeX s) δ,
  fun s => hRate (Axial.timeX s) δ,0⟩

theorem zero_heat (δ : ℝ) : (baseGauge δ).H 0 = 0 := by
  norm_num [baseGauge,heat,Prompt.heat,bump,y,Axial.timeX]

theorem diff_heat (δ s : ℝ) : HasDerivAt (baseGauge δ).H ((baseGauge δ).D s) s := by
  have hx := Axial.timeX_deriv s
  have hy : HasDerivAt (fun t => y (Axial.timeX t)) (-y (Axial.timeX s)) s :=
    hx.const_sub 1
  have hold := Prompt.diff_heat δ s
  have hh := (HasDerivAt.const_mul (30*δ) ((hx.mul hy).sub ((((hy.pow 2).sub (hy.pow 7)).const_mul (1-δ)).div_const 5)))
  apply (hold.add hh).congr_deriv
  simp only [baseGauge,hRate,z,heat,bump,Prompt.gauge,Prompt.hRate,Axial.r,y,R]
  ring

theorem baseGauge_ok (δ T : ℝ) (μ₀ : Measure (Space 3)) (k : Fin 3) (p : Space 3) :
    (baseGauge δ).Valid (Clock.basic.scheme μ₀ k p T) T :=
  ⟨zero_heat δ,fun s _ => diff_heat δ s,(Clock.valid_basic T).positive⟩

#print axioms heat_pos
#print axioms baseGauge_ok

def gauge (δ κ : ℝ) : Gauge := ⟨(baseGauge δ).H,(baseGauge δ).D,κ⟩

theorem valid (δ κ T : ℝ) (μ₀ : Measure (Space 3)) (k : Fin 3) (p : Space 3) :
    (gauge δ κ).Valid (Clock.basic.scheme μ₀ k p T) T :=
  ⟨zero_heat δ,fun s _ => diff_heat δ s,(Clock.valid_basic T).positive⟩

#print axioms valid

end Prompt.Pivot

end Dual

end
end Landau.Sharp
