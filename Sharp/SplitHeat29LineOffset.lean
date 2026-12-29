module
public import Sharp.SplitHeat29LineTimes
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

namespace BeamModel
open Turn Two Landau.Velocity.Walk
variable {i j k : Fin d} {T : ℝ} {G : Profile} {p : Space d}

variable {τ σ : ℕ → ℝ} {z : ℝ}

def abS (T s : ℝ) := ((trialHeat T).axial s-(trialHeat T).H s)/(s*T)
def cS (T s : ℝ) := (Orbit.clock.c s-1)/(2*T)
def xS (T s : ℝ) := Orbit.clock.u s / T

theorem Pair.ab_lim (h : Pair τ σ z) :
    Tendsto (fun m => abS (τ m) (σ m)) atTop (𝓝 (-Leading.B z)) := by
  have hh := (h.s0.mul ((h.ratio.const_mul 5).const_sub 11)).sub
    ((h.ratio.const_mul 2).const_sub 4)
  rw [zero_mul,zero_sub] at hh
  refine hh.congr' (Eventually.of_forall fun m => ?_)
  have ht := h.pos m
  have hs := h.spos m
  dsimp only [abS,trialHeat]
  field_simp

theorem Pair.c_lim (h : Pair τ σ z) :
    Tendsto (fun m => cS (τ m) (σ m)) atTop (𝓝 z) := by
  have hh := (((c_first.comp h.small).mul h.ratio).div_const 2)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
  refine hh.congr' (Eventually.of_forall fun m => ?_)
  have ht := h.pos m
  have hs := h.spos m
  dsimp only [Function.comp_apply,cS]
  field_simp

theorem Pair.x_lim (h : Pair τ σ z) :
    Tendsto (fun m => xS (τ m) (σ m)) atTop (𝓝 z) := by
  have hh := (X_first.comp h.small).mul h.ratio
  rw [one_mul] at hh
  refine hh.congr' (Eventually.of_forall fun m => ?_)
  have ht := h.pos m
  have hs := h.spos m
  dsimp only [Function.comp_apply,xS]
  field_simp

theorem Pair.M_lim (h : Pair τ σ z) (hd : 2 ≤ d) :
    Tendsto (fun m => M d (σ m)) atTop (𝓝 (Axial.n (order d))) := by
  have hh := ((((thermal' hd 0).continuousAt.tendsto.comp h.s0).div_const (order d)).const_add 1)
  rw [show thermalFactor d 0 = 1 by simp [thermalFactor] ] at hh
  exact hh

theorem Pair.g_lim (h : Pair τ σ z) (hd : 2 ≤ d) :
    Tendsto (fun m => g d (σ m)) atTop (𝓝 (2*Axial.n (order d))) := by
  have hh := (g' hd 0).continuousAt.tendsto.comp h.s0
  rw [g_zero] at hh
  exact hh

theorem Pair.base_lim (h : Pair τ σ z) (d : ℕ) :
    Tendsto (fun m => Line.base d (σ m)) atTop (𝓝 (order d + 1)) := by
  have hh := (base' d 0).continuousAt.tendsto.comp h.s0
  rw [show Line.base d 0 = order d+1 by simp [Line.base,massB,unit_eq] ] at hh
  exact hh

#print axioms Pair.ab_lim
#print axioms Pair.c_lim

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
