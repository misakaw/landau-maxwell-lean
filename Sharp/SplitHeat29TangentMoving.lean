module
public import Sharp.SplitHeat29TangentWindow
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

theorem Window.slope (h : Window τ σ ρ z y) {f : ℝ → ℝ} {c : ℝ}
    (hf : f 0 = 0) (hf' : HasDerivAt f c 0) :
    Tendsto (fun m => f (σ m)/τ m) atTop (𝓝 (c*z)) := by
  have hh := ((Chord.first_limit hf hf').comp h.toPair.small).mul h.ratio
  refine hh.congr' (Eventually.of_forall fun m => ?_)
  have ht := h.toPair.pos m
  have hs := h.toPair.spos m
  dsimp only [Function.comp_apply]
  field_simp

theorem Window.temp (h : Window τ σ ρ z y) (hd : 2 ≤ d) :
    Tendsto (fun m => thermalFactor d (σ m)) atTop (𝓝 1) := by
  have he := (R_zero' hd).continuousAt.tendsto.comp h.toPair.s0
  rw [R_zero] at he
  exact he

theorem Window.W_lim (h : Window τ σ ρ z y) (hd : 2 ≤ d) :
    Tendsto (fun m => (W d (σ m)-2*thermalFactor d (σ m))/τ m) atTop (𝓝 (2*z)) := by
  refine h.slope (f:=fun s => W d s-2*thermalFactor d s) (by norm_num [W,drive_zero,R_zero]) ?_
  apply (((drive_zero' hd).add_const 1).sub ((R_zero' hd).const_mul 2)).congr_deriv
  ring

theorem Window.coldLin_lim (h : Window τ σ ρ z y) (hd : 2 ≤ d) :
    Tendsto (fun m => coldLin d (σ m) (Tangent.right d (τ m) (σ m))) atTop (𝓝 0) := by
  have ha := (drive_zero' hd).continuousAt.tendsto.comp h.toPair.s0
  have hb := c_zero'.continuousAt.tendsto.comp h.toPair.s0
  have hg := (Yh_zero' hd).continuousAt.tendsto.comp h.toPair.s0
  have he := (Yc_zero' hd).continuousAt.tendsto.comp h.toPair.s0
  have hf := (Fh' hd 0).continuousAt.tendsto.comp h.toPair.s0
  have hx := (Fc' d 0).continuousAt.tendsto.comp h.toPair.s0
  have hr := (R_zero' hd).continuousAt.tendsto.comp h.toPair.s0
  have hv := h.right hd
  have hh := (hv.const_mul 2).mul ((ha.const_mul (-beta d)).sub
    (h.toPair.s0.const_mul (2*beta d)))
  have hi := (hr.const_mul (2*beta d)).mul (hv.pow 2)
  have hj := ((hb.pow 2).mul hr).div_const 2
  have hk := (hb.const_mul 2).mul
    ((hg.const_mul (beta d)).sub (he.const_mul (Axial.n (order d))))
  have hl := (((((hh.add hi).sub hj).add hk).add (hf.const_mul (2*beta d))).sub
    (hx.const_mul (2*Axial.n (order d)))).add_const (2*Axial.n (order d))
  exact relimit hl (cold_zero d)

#print axioms Window.W_lim
#print axioms Window.coldLin_lim

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
