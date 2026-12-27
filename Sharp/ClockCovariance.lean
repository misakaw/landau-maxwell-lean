module
public import Sharp.ClockedFlow
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


def clockDot (x y : Space d) := ∑ i, x i * y i

@[simp] theorem clockDot_self (x : Space d) : clockDot x x = r2 x := by
  simp only [clockDot,r2,pow_two]

theorem clockDot_diff (x y : Space d) :
    r2 (x-y) = r2 x + r2 y - 2 * clockDot x y := by
  unfold r2 clockDot
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

def clockCross (μ : Measure (Space d)) (a b r : ℝ) (i : Fin d) :=
  Real.sqrt (prescribed μ (a*r) i) * Real.sqrt (prescribed μ (b*r) i)

theorem spin_cross (x y : Space d) (i : Fin d) :
    (∑ k, ∑ l, (spinVec k l x) i * (spinVec k l y) i) =
      2 * (clockDot x y - x i*y i) := by
  have he (k l : Fin d) :
      (spinVec k l x) i * (spinVec k l y) i =
      (x k*y k * e l i * e l i - x k*y l * e k i * e l i) +
      (x l*y l * e k i * e k i - x l*y k * e l i * e k i) := by
    simp only [spinVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  simp_rw [he]
  rw [Finset.sum_congr rfl (fun k _ => Finset.sum_add_distrib),Finset.sum_add_distrib,
    Finset.sum_comm (f := fun k l => x l*y l * e k i * e k i - x l*y k * e l i * e k i)]
  simp only [e,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,clockDot]
  ring

variable [NeZero d]

/-- Conditional cross variation of the same coordinate at two horizons. -/
theorem noise_clock_cross (hd : 2 ≤ d) (μ : Measure (Space d)) (a b r : ℝ)
    (x y : Space d) (i : Fin d) :
    uniform (fun c => (clockSystem μ a).noise c r x i * (clockSystem μ b).noise c r y i) =
      2 * (Real.sqrt a * Real.sqrt b) *
        (clockCross μ a b r i + (clockDot x y - x i * y i) / order d) := by
  have hn := count_pos d
  have hq := order_pos hd
  let F (c : Channel d) :=
    (clockSystem μ a).noise c r x i * (clockSystem μ b).noise c r y i
  have hc (k : Fin d) : F (.inl k) =
      Real.sqrt a * Real.sqrt b * (2 * count d) * clockCross μ a b r k * e k i * e k i := by
    simp only [F,clockSystem,physical,maxwellSystem,maxwellNoise,Pi.smul_apply,smul_eq_mul,clockCross]
    linear_combination
      (Real.sqrt a * Real.sqrt b * Real.sqrt (prescribed μ (a*r) k) *
        Real.sqrt (prescribed μ (b*r) k) * e k i * e k i) *
        Real.sq_sqrt (show 0 ≤ 2*count d by positivity)
  have hr (k l : Fin d) : F (.inr (k,l)) =
      (Real.sqrt a * Real.sqrt b * (count d / order d)) *
        (spinVec k l x i * spinVec k l y i) := by
    simp only [F,clockSystem,physical,maxwellSystem,maxwellNoise,Pi.smul_apply,smul_eq_mul]
    linear_combination (Real.sqrt a * Real.sqrt b * spinVec k l x i * spinVec k l y i) *
      Real.sq_sqrt (show 0 ≤ count d / order d by positivity)
  change (count d)⁻¹ * (∑ c, F c) = _
  rw [channels]
  simp_rw [hc,hr,← Finset.mul_sum]
  rw [spin_cross]
  simp only [e,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  field_simp

theorem noise_clock_total (hd : 2 ≤ d) (μ : Measure (Space d)) (a b r : ℝ)
    (x y : Space d) :
    uniform (fun c => clockDot ((clockSystem μ a).noise c r x)
        ((clockSystem μ b).noise c r y)) =
      2 * (Real.sqrt a * Real.sqrt b) * ((∑ i, clockCross μ a b r i) + clockDot x y) := by
  have he : uniform (fun c => clockDot ((clockSystem μ a).noise c r x)
        ((clockSystem μ b).noise c r y)) =
      ∑ i, uniform (fun c => (clockSystem μ a).noise c r x i *
        (clockSystem μ b).noise c r y i) := by
    unfold uniform clockDot
    rw [Finset.sum_comm,Finset.mul_sum]
  rw [he]
  simp_rw [noise_clock_cross hd,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_div,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hq := order_pos hd
  have hx : ∑ i, x i*y i = clockDot x y := rfl
  rw [hx,show ((d:ℝ)*clockDot x y - clockDot x y) / order d = clockDot x y by
    rw [div_eq_iff hq.ne']; unfold order; ring]

#print axioms noise_clock_cross
#print axioms noise_clock_total

end
end Landau.Sharp
