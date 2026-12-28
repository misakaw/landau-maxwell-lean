module
public import Sharp.Pivot28Pair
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

variable {σ l u v : ℝ}

/-- The half-speed clock gives a smaller axial cost and a slightly
larger mixed coefficient. -/
def halfMean (t σ l u : ℝ) :=
  (2/5+59*l/100+5/3*l*t/σ^2)/(1-u*l)
def halfMatrix (l u : ℝ) :=
  69/100+31/100*(l/(1-u*l))+63/100*(l/(1-u*l))^2

theorem lambda_bound (ht : 0 < t) (hs : Boost.inside t δ) :
    δ / scale t ≤ 1/4 := by
  apply (div_le_iff₀ (scale_pos ht)).mpr
  have hx := Axial.timeX_pos ht
  change δ ≤ 1/4*(Axial.timeX t*(2-Axial.timeX t))
  have hb := hs.2.2
  unfold Boost.boundary at hb
  nlinarith only [hb,hx,sq_nonneg (Axial.timeX t)]

theorem Window.accurate (h : Window t σ l) (hu : u ∈ Icc 0 σ) :
    2/((1-u*l)*(3-u)) ≤ 341/500 := by
  have hr := (h.pin hu).1
  have hp : 0 < 1-u*l := by linarith only [hr]
  have hx : 2949/1000 ≤ 3-u := by linarith only [hu.2,h.top]
  rw [div_le_iff₀ (mul_pos hp (by linarith only [hx]))]
  linarith only [mul_le_mul hr hx (by norm_num) hp.le]

theorem Window.half_cost (h : Window t σ l) (hu : u ∈ Icc 0 σ) (hl : l ≤ 1/4) :
    halfMean t σ l u + halfMatrix l u ≤ meanCost t σ l u + matrixCost l u := by
  have hr := (h.pin hu).1
  have hp : 0 < 1-u*l := by linarith only [hr]
  have hm : halfMean t σ l u ≤ meanCost t σ l u := by
    apply div_le_div_of_nonneg_right _ hp.le
    linarith
  have ha : l/(1-u*l) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith only [hl,hr])
  unfold halfMatrix matrixCost
  linarith only [ha,hm]

theorem half_velocity (hl : 0 ≤ l) (h : (2*v)^2 ≤ 341/500*(89/1000*l)) :
    (2*v)^2 ≤ 69/100*(11/125*l) := by
  linarith only [h,hl]

#print axioms lambda_bound
#print axioms Window.accurate
#print axioms Window.half_cost
#print axioms half_velocity

end Prompt.Pivot

end Dual

end
end Landau.Sharp
