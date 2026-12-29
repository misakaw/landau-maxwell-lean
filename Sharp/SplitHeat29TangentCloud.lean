module
public import Sharp.SplitHeat29TangentMargin
public import Sharp.SplitHeat29TangentConclude
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Tangent
open Turn Two Landau.Velocity.Walk BeamModel
variable {i j k : Fin d} {T δ : ℝ} {G : Profile} {p : Space d}

variable [NeZero d]

structure Ready (d : ℕ) [NeZero d] (t : ℝ) : Prop where
  pos : 0 < t
  small : t ≤ 1/4
  trial : LineTrial d t
  rates : Rates d t
  entropy : EntropyBound d t
  cost : price d t ≤ 1/100/t
  margin : BeamModel.principal d t (Orbit.clock.u t)+BeamModel.allowance d t t+t/4 ≤ (d:ℝ)+1

theorem ready (hd : 3 ≤ d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Ready d t := by
  have hd' : 2 ≤ d := by omega
  have he : (0:ℝ) < 1/100 := by norm_num
  filter_upwards [self_mem_nhdsWithin,Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4),
    BeamModel.trial hd,uniform hd' he,entropy hd',affordable hd' he,slack hd]
    with t ht hh ha hb hc he' hm
  exact ⟨ht,hh.2,ha,hb,hc,he',hm⟩

theorem cloud {ι : Type} [Fintype ι] {B : Cloud ι d}
    (h : Ready d t) (hspin : SpinBound d t)
    (hv : MomentFlow ν) (he : ν 0 = B.start)
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k)
    (hδ : diffusivity B.start k ≤ scale t) :
    ScaledD ν t + t/4 + 1/32*(diffusivity B.start k/t) ≤ (d:ℝ)+1 := by
  have hx := physical hv he h.pos hk hδ h.small h.trial h.rates
  have hu := finish hv he h.pos hk hδ (by linarith only [h.small]) hspin h.entropy h.cost hx
  linarith only [hu,h.margin]

#print axioms ready
#print axioms cloud

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
