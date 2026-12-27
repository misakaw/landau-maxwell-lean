module
public import Sharp.ClockAxisLimit
public import Sharp.ClockOrthogonal
public import Sharp.ClockEnergy
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


/-- All conditional kernels are centered by their own linear mean.
Their variances are averaged over the original label before division. -/
def clockTemp (μ : Measure (Space d)) (t : ℝ) (i : Fin d) :=
  1 + thermalFactor d t*(diagonal μ i-1)

def clockVar (μ : Measure (Space d)) (t : ℝ) (i : Fin d) :=
  clockTemp μ t i - Real.exp (-2*t)^2*diagonal μ i

def clockVarHalf (μ : Measure (Space d)) (t : ℝ) (i : Fin d) :=
  relaxationRate d*(1-clockTemp μ t i)/2 + 2*Real.exp (-2*t)^2*diagonal μ i

def clockResidual (hd : 2 ≤ d) (hs : Standard μ) (t : ℝ) (i : Fin d) (A : ℝ) :=
  clockCoordSpeed hd hs i t - 4*Real.exp (-2*t)^2*diagonal μ i -
    2*A*clockVarHalf μ t i + A^2*clockVar μ t i

theorem clockTemp_eq (hv : MomentFlow ν) (he : ν 0 = μ) (ht : 0 ≤ t) (i : Fin d) :
    clockTemp μ t i = diagonal (ν t) i := by
  have hm := hv.covariance_formula (hv.normal 0 le_rfl).normalized ht i i
  rw [ite_eq_left rfl,he] at hm
  unfold clockTemp Velocity.diagonal
  linarith only [hm]

theorem clock_axis_floor (hd : 2 ≤ d) (ht : 0 < t) :
    (d:ℝ)*Real.exp (-2*t)^2 < 1+order d * thermalFactor d t := by
  let q := order d
  have hq : 0 < q := order_pos hd
  have h₁ := Real.add_one_lt_exp (show 4*t ≠ 0 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-4*t/q)) hq.le
  have h₃ : (d:ℝ) < Real.exp (4*t) + q*Real.exp (-4*t/q) := by
    rw [mul_add,mul_div_cancel₀ _ hq.ne',mul_one] at h₂
    have hqd : (d:ℝ) = q+1 := by unfold q order; ring
    linarith only [h₁,h₂,hqd]
  have ht' := mul_lt_mul_of_pos_right h₃ (Real.exp_pos (-4*t))
  rw [add_mul,← Real.exp_add,show 4*t + -4*t = 0 by ring,Real.exp_zero,
    mul_assoc,← Real.exp_add] at ht'
  have he : -4*t/q + -4*t = -relaxationRate d * t := by
    unfold relaxationRate
    change _ = -(4*(d:ℝ)/q)*t
    field_simp
    unfold q order
    ring
  rwa [he,show -4*t = -2*t + -2*t by ring,Real.exp_add,← pow_two] at ht'

theorem clockVar_pos (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t) (i : Fin d) :
    0 < clockVar μ t i := by
  have h := clock_axis_floor hd ht
  have hj := mul_nonneg (sub_nonneg.mpr (thermalFactor_le_sq hd t ht.le))
    (sub_nonneg.mpr (hs.second_bound i))
  unfold order at h
  unfold clockVar clockTemp
  linarith only [h,hj]

theorem clockVar_deriv (μ : Measure (Space d)) (t : ℝ) (i : Fin d) :
    HasDerivAt (fun u => clockVar μ u i) (2*clockVarHalf μ t i) t := by
  have hT := ((((hasDerivAt_id' t).const_mul (-relaxationRate d)).exp).mul_const
    (diagonal μ i-1)).const_add 1
  have hU := ((((hasDerivAt_id' t).const_mul (-2)).exp).pow 2).mul_const (diagonal μ i)
  apply (hT.sub hU).congr_deriv
  unfold clockVarHalf clockTemp thermalFactor
  ring

#print axioms clockVar_pos
#print axioms clockVar_deriv

end
end Landau.Sharp
