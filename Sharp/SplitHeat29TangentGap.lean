module
public import Sharp.SplitHeat29TangentCone
public import Sharp.Early28Slope
public import Sharp.ThinLine28
public import Sharp.ThinConcentration28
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

def Spin (d : ℕ) [NeZero d] : Prop := ∀ᶠ t in 𝓝[>] (0:ℝ), SpinBound d t

omit [NeZero d] in
theorem length : ∀ᶠ t in 𝓝[>] (0:ℝ), t ≤ scale t := by
  filter_upwards [self_mem_nhdsWithin,
    Early.scaleSlope.eventually (lt_mem_nhds (by norm_num : (1:ℝ)<2))] with t ht hh
  have he := (lt_div_iff₀ (show 0 < t from ht)).mp hh
  simpa only [one_mul] using he.le

theorem gap_of_spin (hd : 3 ≤ d) (hu : Spin d) :
    ∃ ε > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∀ (ξ : Curve d) (i : Fin d), MomentFlow ξ →
        MinDiffusion (ξ 0) (diffusivity (ξ 0) i) →
          ScaledD ξ t + t/4 + min ε (1/32*(diffusivity (ξ 0) i/t)) ≤ (d:ℝ)+1 := by
  obtain ⟨a,ha,hh⟩ := Thin.strict_gap (d:=d) (by omega) 1 one_pos
  refine ⟨a/2,half_pos ha,?_⟩
  filter_upwards [Ioc_mem_nhdsGT ha,hh,ready hd,hu,length] with t ht hg hr hs hl
  intro ξ i hv hm
  rcases le_total (diffusivity (ξ 0) i) (scale t) with h|h
  · exact (add_le_add le_rfl (min_le_right _ _)).trans (cone hr hs hv hm h)
  have he := hg ξ hv (fun j => by rw [one_mul];exact hl.trans (h.trans (hm.2.2 j)))
  refine (add_le_add le_rfl (min_le_left _ _)).trans ?_
  linarith only [he,ha,ht.2]

theorem weak_of_spin (hd : 3 ≤ d) (hu : Spin d) :
    ∃ ε > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∀ ξ : Curve d, Weak ξ → Normalized (ξ 0) →
        ∃ w : Space d, r2 w = 1 ∧ ScaledD ξ t + t/4 +
          min ε (1/32*(Thin.transverse (ξ 0) w / order d / t)) ≤ (d:ℝ)+1 := by
  have hd' : 2 ≤ d := by omega
  obtain ⟨a,ha,hh⟩ := gap_of_spin hd hu
  refine ⟨a,ha,?_⟩
  filter_upwards [self_mem_nhdsWithin,hh] with t ht hg
  intro ξ hv hn
  obtain ⟨η,i,w,hm,hk,hw,he,hv'⟩ := Thin.axes hd' hv hn
  refine ⟨w,hw,?_⟩
  rw [he,mul_div_cancel_left₀ _ (order_pos hd').ne',← hv' t ht]
  exact hg η i hm hk

#print axioms gap_of_spin
#print axioms weak_of_spin

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
