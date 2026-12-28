module
public import Sharp.Charge28Model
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

namespace Prompt
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ : ℝ}

structure Zone (x δ : ℝ) : Prop where
  pos : 0 < x
  hi : x ≤ 13/50
  low : 0 ≤ δ
  top : δ ≤ 1/5

namespace Zone

theorem y_pos (h : Zone x δ) : 0 < y x := by unfold y;linarith only [h.hi]

theorem unit_pos (h : Zone x δ) : 0 < unit x := by
  have he : unit x = x*(1+y x) := by unfold unit y;ring
  rw [he]
  have := h.pos
  have := h.y_pos
  positivity

theorem bounds (h : Zone x δ) :
    0 < lower x δ ∧ 0 < higher x ∧ 0 < VH x δ ∧ 0 < VC x δ ∧ 0 < heat x δ := by
  have hy := h.y_pos
  have hs := h.unit_pos
  have hx := h.pos
  have hd := h.low
  have he : 0 < 1-δ := by linarith only [h.top]
  have hw : width x = unit x*(y x)^2*(1+(y x)^2)/2 := by unfold unit width;ring
  have hp : 0 < width x := by rw [hw];positivity
  have hf : unit x-width x = (unit x)^2*(1+(y x)^2/2) := by unfold width unit;ring
  have hu : VH x δ = (unit x)^2*(1+2*(y x)^2)+2*δ*(y x)^4*unit x := by
    unfold VH BH z R unit
    ring
  have hv : VC x δ = unit x*(1+(y x)^2+(1-δ)*(y x)^4) := by
    unfold VC BC z R unit
    ring
  have hg : heat x δ = δ*x*y x+(1-δ)*x^3*y x*(1+3/2*y x+3/2*(y x)^2+(y x)^3) := by
    unfold heat y
    ring
  rw [lower,higher,hf,hu,hv,hg]
  exact ⟨by positivity,by positivity,by positivity,by positivity,by positivity⟩

theorem weight_pos (h : Zone x δ) :
    0 < 2*heat x δ+3*x^3 ∧ 0 < 2*heat x δ+3*x^2 := by
  have := h.bounds.2.2.2.2
  have := h.pos
  constructor <;> positivity

end Zone

def gauge (δ : ℝ) : Gauge := ⟨fun s => heat (Axial.timeX s) δ,
  fun s => hRate (Axial.timeX s) δ,0⟩

theorem zero_heat (δ : ℝ) : (gauge δ).H 0 = 0 := by
  norm_num [gauge,heat,y,Axial.timeX]

theorem diff_heat (δ s : ℝ) : HasDerivAt (gauge δ).H ((gauge δ).D s) s := by
  have hx := Axial.timeX_deriv s
  have hy : HasDerivAt (fun t => y (Axial.timeX t)) (-y (Axial.timeX s)) s :=
    hx.const_sub 1
  have hw := ((hy.pow 4).const_mul 3).const_sub 1 |>.add ((hy.pow 5).const_mul 2)
  apply ((hx.mul hy).sub (((hy.pow 2).const_mul ((1-δ)/2)).mul hw)).congr_deriv
  simp only [gauge,hRate,z,heat,Axial.r,y,R,Pi.pow_apply,Pi.add_apply]
  ring

theorem gauge_ok (δ T : ℝ) (μ₀ : Measure (Space 3)) (k : Fin 3) (p : Space 3) :
    (gauge δ).Valid (Clock.basic.scheme μ₀ k p T) T :=
  ⟨zero_heat δ,fun s _ => diff_heat δ s,(Clock.valid_basic T).positive⟩

#print axioms Zone.bounds
#print axioms gauge_ok

end Prompt

end Dual

end
end Landau.Sharp
