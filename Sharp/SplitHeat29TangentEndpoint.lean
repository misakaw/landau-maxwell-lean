module
public import Sharp.SplitHeat29TangentTerminal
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

variable {τ σ ρ : ℕ → ℝ} {z y : ℝ}

theorem priceH_lim (hd : 2 ≤ d) (hw : Window τ τ τ 1 1) :
    Tendsto (fun m => τ m*priceH d (τ m)) atTop (𝓝 0) := by
  have hn := n_pos hd
  have ha := hw.toPair.a_lim hd
  have hh := (Chord.first_limit (Nh_zero d) (Nh_zero' hd)).comp hw.time
  have hv := (Chord.first_limit (Vh_zero d) (Vh_zero' hd)).comp hw.time
  have ht : Tendsto (fun m => nakedH d (τ m)) atTop (𝓝 1) :=
    unscale hw.toPair.T0 hw.toPair.pos ((top_first hd).comp hw.time)
  have h₁ := (ha.div_const 12).mul ((((hw.tilt hd).add_const 1).mul hv).sub
    (hh.const_mul 2))
  have h₂ := ((hh.sub (ht.mul hv)).const_mul 2).div
    ((cap_scale hd).comp hw.time) (by positivity)
  have he := h₁.add h₂
  refine (relimit he (y:=0) (by ring)).congr' ?_
  exact Eventually.of_forall fun m => (priceH_scale d (hw.toPair.pos m)).symm

theorem priceC_lim (hd : 2 ≤ d) (hw : Window τ τ τ 1 1) :
    Tendsto (fun m => τ m*priceC d (τ m)) atTop (𝓝 0) := by
  have hn := n_pos hd
  have hb := hw.toPair.d_lim hd
  have hh := (Nc_zero' hd).continuousAt.tendsto.comp hw.toPair.T0
  have hv := (Vc_zero' hd).continuousAt.tendsto.comp hw.toPair.T0
  rw [Nc_zero] at hh
  rw [Vc_zero] at hv
  have ht : Tendsto (fun m => nakedC d (τ m)) atTop (𝓝 (1/2)) :=
    unscale hw.toPair.T0 hw.toPair.pos ((low_first hd).comp hw.time)
  have h₁ := ((cold_error hd).comp hw.time).add (hb.mul
    ((((hw.base hd).add_const (1/2)).mul hv).sub (hh.const_mul 2)))
  have h₂ := ((hh.sub (ht.mul hv)).const_mul 2).div
    ((E_scale hd).comp hw.time) (by positivity)
  have he := (h₁.div_const 4).add h₂
  refine (relimit he (y:=0) (by ring)).congr' ?_
  exact Eventually.of_forall fun m => (priceC_scale d (hw.toPair.pos m)).symm

theorem affordable (hd : 2 ≤ d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), price d t ≤ ε/t := by
  by_contra hh
  have hf : ∃ᶠ t in 𝓝[>] (0:ℝ), ε/t < price d t := by
    simpa only [Filter.Frequently,not_lt] using hh
  obtain ⟨τ,ht,hu⟩ := exists_seq_forall_of_frequently (hf.and_eventually
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin))
  have hw := terminal_window ht (fun m => (hu m).2)
  have hx := (priceH_lim hd hw).add ((priceC_lim hd hw).const_mul (order d))
  rw [mul_zero,add_zero] at hx
  obtain ⟨m,hm⟩ := (hx.eventually (gt_mem_nhds he)).exists
  have he' := (div_lt_iff₀ (hu m).2).mp (hu m).1
  unfold price at he'
  linarith only [he',hm]

#print axioms affordable

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
