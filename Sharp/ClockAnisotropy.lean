module
public import Sharp.ClockDistance
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


/-- Component of the mixed second moment orthogonal to its trace.
The factor d avoids dividing by d at each discrete update. -/
def clockAxis (i : Fin d) (x y : Space d) := (d:ℝ)*(x i*y i)-clockDot x y

def clockAxisRate (d : ℕ) (a b : ℝ) :=
  2 * (a + b + Real.sqrt a * Real.sqrt b / order d)

def clockAxisSource (μ : Measure (Space d)) (i : Fin d) (a b r : ℝ) :=
  2 * (Real.sqrt a * Real.sqrt b) * ((d:ℝ)*clockCross μ a b r i-∑ j, clockCross μ a b r j)

theorem clockAxisSource_cont (μ : Measure (Space d)) (i : Fin d) (a b : ℝ) :
    Continuous (clockAxisSource μ i a b) := by
  have hh (j : Fin d) : Continuous (fun x => clockCross μ a b x j) :=
    (((prescribed_cont μ j).comp (continuous_const.mul continuous_id)).sqrt.mul
      ((prescribed_cont μ j).comp (continuous_const.mul continuous_id)).sqrt)
  exact continuous_const.mul ((continuous_const.mul (hh i)).sub
    (continuous_finsetSum _ fun j _ => hh j))

theorem uniform_subtract {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    uniform (fun i => f i - g i) = uniform f - uniform g := by
  simp only [uniform,Finset.sum_sub_distrib,mul_sub]

theorem clock_axis_sign (i : Fin d) (x y v w : Space d) (a b : ℝ) (hr : 0 ≤ r) :
    (clockAxis i (move r x (a • ((-2:ℝ) • x)) v true)
        (move r y (b • ((-2:ℝ) • y)) w true) +
      clockAxis i (move r x (a • ((-2:ℝ) • x)) v false)
        (move r y (b • ((-2:ℝ) • y)) w false))/2 =
      (1-2*a*r)*(1-2*b*r)*clockAxis i x y + r*clockAxis i v w := by
  unfold clockAxis
  have he := clock_sign x y v w a b hr
  simp only [move,ite_true,ite_false,Bool.false_eq_true,Pi.add_apply,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at he ⊢
  linear_combination (d:ℝ)*(v i*w i) * Real.sq_sqrt hr - he

variable [NeZero d]

theorem noise_clock_axis (hd : 2 ≤ d) (μ : Measure (Space d)) (i : Fin d) (a b r : ℝ)
    (x y : Space d) :
    uniform (fun c => clockAxis i ((clockSystem μ a).noise c r x)
        ((clockSystem μ b).noise c r y)) =
      clockAxisSource μ i a b r -
        (2 * (Real.sqrt a * Real.sqrt b)/order d)*clockAxis i x y := by
  unfold clockAxis clockAxisSource
  rw [uniform_subtract,uniform_mul,noise_clock_cross hd,noise_clock_total hd]
  have hq := order_pos hd
  field_simp
  unfold order
  ring

theorem clock_axis_jump (hd : 2 ≤ d) (μ : Measure (Space d)) (i : Fin d)
    (a b : ℝ) (hr : 0 ≤ r) (k : ℕ) (x y : Space d) :
    uniform (fun u => clockAxis i ((clockSystem μ a).step r k u x)
      ((clockSystem μ b).step r k u y)) =
      clockEuler (clockAxisRate d a b) (4*a*b) (clockAxisSource μ i a b)
        r (clockAxis i x y) k := by
  rw [uniform_pair]
  let G c := clockAxis i ((clockSystem μ a).noise c (k*r) x)
    ((clockSystem μ b).noise c (k*r) y)
  have h (c : Channel d) :
      (clockAxis i ((clockSystem μ a).step r k (c,true) x)
          ((clockSystem μ b).step r k (c,true) y) +
        clockAxis i ((clockSystem μ a).step r k (c,false) x)
          ((clockSystem μ b).step r k (c,false) y))/2 =
        (1-2*a*r)*(1-2*b*r)*clockAxis i x y + r*G c :=
    clock_axis_sign i x y _ _ a b hr
  simp_rw [h]
  rw [uniform_add,uniform_const,uniform_mul]
  unfold G
  rw [noise_clock_axis hd]
  unfold clockEuler clockAxisRate
  ring

#print axioms clock_axis_jump

end
end Landau.Sharp
