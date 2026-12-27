module
public import Sharp.ClockCovariance
public import Sharp.ClockEuler
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


/-- Decay rate of the cross moment at two different horizons. -/
def clockRate (a b : ℝ) := 2 * (a + b - Real.sqrt a * Real.sqrt b)

def clockSource (μ : Measure (Space d)) (a b r : ℝ) :=
  2 * (Real.sqrt a * Real.sqrt b) * ∑ i, clockCross μ a b r i

theorem clockRate_pos (ha : 0 < a) (hb : 0 < b) : 0 < clockRate a b := by
  unfold clockRate
  linarith only [ha,hb,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le,
    sq_nonneg (Real.sqrt a - Real.sqrt b)]

theorem clockSource_cont (μ : Measure (Space d)) (a b : ℝ) :
    Continuous (clockSource μ a b) := by
  unfold clockSource clockCross
  exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
    (((prescribed_cont μ i).comp (continuous_const.mul continuous_id)).sqrt.mul
      ((prescribed_cont μ i).comp (continuous_const.mul continuous_id)).sqrt))

theorem clock_sign (x y v w : Space d) (a b : ℝ) (hr : 0 ≤ r) :
    (clockDot (move r x (a • ((-2:ℝ) • x)) v true)
        (move r y (b • ((-2:ℝ) • y)) w true) +
      clockDot (move r x (a • ((-2:ℝ) • x)) v false)
        (move r y (b • ((-2:ℝ) • y)) w false))/2 =
      (1-2*a*r)*(1-2*b*r)*clockDot x y + r*clockDot v w := by
  simp only [clockDot,move,ite_true,ite_false,Bool.false_eq_true,Pi.add_apply,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (v i*w i) * Real.sq_sqrt hr

variable [NeZero d]

theorem clock_jump (hd : 2 ≤ d) (μ : Measure (Space d)) (a b : ℝ) (hr : 0 ≤ r)
    (k : ℕ) (x y : Space d) :
    uniform (fun u => clockDot ((clockSystem μ a).step r k u x)
      ((clockSystem μ b).step r k u y)) =
      clockEuler (clockRate a b) (4*a*b) (clockSource μ a b) r (clockDot x y) k := by
  rw [uniform_pair]
  let G c := clockDot ((clockSystem μ a).noise c (k*r) x)
    ((clockSystem μ b).noise c (k*r) y)
  have h (c : Channel d) :
      (clockDot ((clockSystem μ a).step r k (c,true) x)
          ((clockSystem μ b).step r k (c,true) y) +
        clockDot ((clockSystem μ a).step r k (c,false) x)
          ((clockSystem μ b).step r k (c,false) y))/2 =
        (1-2*a*r)*(1-2*b*r)*clockDot x y + r*G c :=
    clock_sign x y _ _ a b hr
  simp_rw [h]
  rw [uniform_add,uniform_const,uniform_mul]
  unfold G
  rw [noise_clock_total hd]
  unfold clockEuler clockRate clockSource
  ring

def clockSample (μ : Measure (Space d)) (z : Space d) (a : ℝ) (n k : ℕ) :=
  (clockSystem μ a).sample (mesh 1 n) z k

def clockProduct (μ : Measure (Space d)) (z : Space d) (a b : ℝ) (n k : ℕ) :=
  ∫ w, clockDot (clockSample μ z a n k w) (clockSample μ z b n k w) ∂toss d

theorem clockProduct_zero (μ : Measure (Space d)) (z : Space d) (a b : ℝ) (n : ℕ) :
    clockProduct μ z a b n 0 = r2 z := by
  change (∫ _w, clockDot z z ∂toss d) = _
  simp

theorem clockProduct_step (hd : 2 ≤ d) (μ : Measure (Space d)) (z : Space d)
    (a b : ℝ) (n k : ℕ) :
    clockProduct μ z a b n (k+1) =
      clockEuler (clockRate a b) (4*a*b) (clockSource μ a b)
        (mesh 1 n) (clockProduct μ z a b n k) k := by
  let X := clockSample μ z a n k
  let Y := clockSample μ z b n k
  let H := fun (w : Seed d) (i : Event d) =>
    clockDot ((clockSystem μ a).step (mesh 1 n) k i (X w))
      ((clockSystem μ b).step (mesh 1 n) k i (Y w))
  have hp : Past k (fun w => (X w,Y w)) :=
    (iterate_past _ _ _).pair (iterate_past _ _ _)
  have hh : Past k H := hp.comp (fun p i =>
    clockDot ((clockSystem μ a).step (mesh 1 n) k i p.1)
      ((clockSystem μ b).step (mesh 1 n) k i p.2))
  have hi := (hp.comp (fun p => clockDot p.1 p.2)).int
  change (∫ w, H w (w k) ∂toss d) = _
  rw [hh.average]
  have hf (w : Seed d) : uniform (H w) =
      clockEuler (clockRate a b) (4*a*b) (clockSource μ a b)
        (mesh 1 n) (clockDot (X w) (Y w)) k :=
    clock_jump hd μ a b (mesh_pos zero_lt_one n).le _ _ _
  simp_rw [hf,clockEuler]
  rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul]
  rfl

#print axioms clockProduct_step

end
end Landau.Sharp
