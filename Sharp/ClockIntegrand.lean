module
public import Sharp.ClockAmplitude
public import Sharp.ClockDeficit
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace ClockJet
open ClockAmp

def heat : ClockJet :=
  ((c 2).mul ((idAmp.left.add idAmp.right).sub ClockAmp.scale.pair)).mul
    (zeroParam (fun x => x-1) (by fun_prop))

theorem heat_v (a b x : ℝ) : heat.v a b x = clockRate a b*(x-1) := rfl

def contribution (W : ClockJet) (z : ClockAmp) := W.mul z.gap

theorem contribution_v (W : ClockJet) (z : ClockAmp) (a b x : ℝ) :
    (W.contribution z).v a b x = W.v a b x * (z.v a x - z.v b x)^2 := by
  rw [← z.gap_v]
  rfl

theorem contribution_m (W : ClockJet) (z : ClockAmp) (t x : ℝ) :
    (W.contribution z).m t t x = W.v t t x * (-2*(z.p t x)^2) := by
  obtain ⟨hv,hl,hr,hm⟩ := z.gap_diag t x
  simp only [contribution,mul,hv,hl,hr,hm,mul_zero,zero_add]

def kernel (hd : 2 ≤ d) (hs : Standard μ) : ClockJet :=
  ((heat.exp.mul (c (2*(d:ℝ)))).contribution ClockAmp.scale).add
    (total fun i => (heat.exp.mul ClockAmp.scale.pair).contribution (root hd hs i))

theorem kernel_v (hd : 2 ≤ d) (hs : Standard μ)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) :
    (kernel hd hs).v a b r = Real.exp (-clockRate a b) *
      (Real.exp (clockRate a b*r) * clockDefect μ a b r) := by
  rw [clockDefect_squares hd hs ha.le hb.le hr,← mul_assoc,← Real.exp_add]
  simp only [kernel,add,total,contribution_v]
  change Real.exp (clockRate a b*(r-1))*(2*(d:ℝ))*(Real.sqrt a-Real.sqrt b)^2 +
    ∑ i, Real.exp (clockRate a b*(r-1))*(Real.sqrt a*Real.sqrt b) *
      (clockRoot μ i a r-clockRoot μ i b r)^2 = _
  rw [← Finset.mul_sum, show -clockRate a b + clockRate a b*r = clockRate a b*(r-1) by ring]
  unfold clockRoot
  ring

theorem kernel_int (hd : 2 ≤ d) (hs : Standard μ)
    (ha : 0 < a) (hb : 0 < b) :
    (∫ x in (0:ℝ)..1, (kernel hd hs).v a b x) = clockDeficit μ a b := by
  rw [clockDeficit,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr ?_
  rw [Set.uIcc_of_le zero_le_one]
  exact fun _ hx => kernel_v hd hs ha hb hx.1

end ClockJet

def clockEnergy (μ : Measure (Space d)) (t x : ℝ) :=
  Real.exp (2*t*(x-1)) * ((d:ℝ)/t + 2*t*∑ i, (clockRootD μ i t x)^2)

def clockSpeedSq (μ : Measure (Space d)) (t : ℝ) :=
  ∫ x in (0:ℝ)..1, clockEnergy μ t x

namespace ClockJet
open ClockAmp

theorem heat_diag (ht : 0 < t) (x : ℝ) : heat.v t t x = 2*t*(x-1) := by
  rw [heat_v,clockRate,Real.mul_self_sqrt ht.le,add_sub_cancel_right]

theorem kernel_m (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t) (x : ℝ) :
    (kernel hd hs).m t t x = -clockEnergy μ t x := by
  simp only [kernel,add,total,contribution_m,mul,exp,heat_diag ht]
  change Real.exp (2*t*(x-1))*(2*(d:ℝ))*(-2*(1/(2*Real.sqrt t))^2) +
    ∑ i, Real.exp (2*t*(x-1))*(Real.sqrt t*Real.sqrt t) *
      (-2*(clockRootD μ i t x)^2) = _
  rw [Real.mul_self_sqrt ht.le,← Finset.mul_sum,← Finset.mul_sum,
    div_pow,mul_pow,Real.sq_sqrt ht.le,clockEnergy]
  ring

end ClockJet

theorem clockDeficit_mixed (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t) :
    Tendsto (fun z : ℝ × ℝ => clockRect (clockDeficit μ) t z.1 z.2)
      clockFilter (𝓝 (-clockSpeedSq μ t)) := by
  have he := (ClockJet.kernel hd hs).rect ht
  simp_rw [ClockJet.kernel_m hd hs ht,intervalIntegral.integral_neg] at he
  refine he.congr' ?_
  have hh := clock_event ht zero_lt_one
  unfold clockFilter
  filter_upwards [hh.prod_mk hh] with z hz
  rw [clockRect,clockRect,ClockJet.kernel_int hd hs hz.1.2.1 hz.2.2.1,
    ClockJet.kernel_int hd hs hz.1.2.1 ht,ClockJet.kernel_int hd hs ht hz.2.2.1,
    ClockJet.kernel_int hd hs ht ht]

#print axioms clockDeficit_mixed

end
end Landau.Sharp
