module
public import Sharp.BlurGram28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur

open Landau.Dynamics Landau.Velocity.Atom

variable {x y z : Space d} {α β q δ : ℝ}


open ClockJet ClockAmp

/-- Damping of the diagonal trace response. -/
def kernelJet : ClockJet :=
  ((ClockJet.c (-2)).mul ((idAmp.left.add idAmp.right).sub ClockAmp.scale.pair)).exp

theorem jet_v (s t x : ℝ) :
    kernelJet.v s t x = Real.exp (-clockRate s t) := by
  simp only [kernelJet,exp,mul,sub,c,zeroParam,add,pair,idAmp,left,right,ClockAmp.scale,
    clockRate,neg_mul]

theorem jet_m (ht : 0 < t) (x : ℝ) :
    kernelJet.m t t x = Real.exp (-2*t) * (1+1/(2*t)) := by
  simp only [kernelJet,exp,mul,sub,c,zeroParam,add,pair,idAmp,left,right,ClockAmp.scale,
    Real.mul_self_sqrt ht.le,add_sub_cancel_right,zero_mul,mul_zero,add_zero,zero_add]
  have hv := Real.sqrt_pos.mpr ht
  field_simp
  ring_nf
  nlinarith only [Real.sq_sqrt ht.le]

theorem kernel_mixed (ht : 0 < t) :
    Tendsto (fun z : ℝ × ℝ =>
      clockRect (fun s t => Real.exp (-clockRate s t)) t z.1 z.2)
      clockFilter (𝓝 (Real.exp (-2*t) * (1+1/(2*t)))) := by
  simpa only [jet_v,jet_m ht,intervalIntegral.integral_const,sub_zero,one_smul] using
    kernelJet.rect ht

#print axioms kernel_mixed

end Blur

end
end Landau.Sharp
