module
public import Sharp.SplitHeat29LineDecay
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

def inflow (d : ℕ) (T s : ℝ) :=
  ((1/12 + order d*T/4)/(d:ℝ)) *
    ((1-Real.exp (fast d*(s-T)))/T - (1-Real.exp (2*(s-T)))/T)

def rS (d : ℕ) (T s : ℝ) := T^3*R d (hotWeight T) (coldWeight T) T s
def pS (d : ℕ) (T s : ℝ) := T^2*L d (hotWeight T) (coldWeight T) T s

theorem Pair.inflow_lim (h : Pair τ σ z) (hd : 2 ≤ d) :
    Tendsto (fun m => inflow d (τ m) (σ m)) atTop (𝓝 (beta d*(1-z)/6)) := by
  have hh := (((((h.T0.const_mul (order d)).div_const 4).const_add (1/12)).div_const
    (d:ℝ)).mul ((h.drop (fast d)).sub (h.drop 2)))
  have hq := order_pos hd
  rw [show (1/12+order d*0/4)/(d:ℝ)*((1-z)*fast d-(1-z)*2) =
      beta d*(1-z)/6 by
    rw [show (d:ℝ) = order d+1 by simp [order] ]
    unfold beta fast
    field_simp
    ring] at hh
  exact hh

theorem Pair.r_lim (h : Pair τ σ z) (hd : 2 ≤ d) :
    Tendsto (fun m => rS d (τ m) (σ m)) atTop (𝓝 (1/12)) := by
  have hh := ((h.exponent (fast d)).div_const 12).add (h.T0.mul (h.inflow_lim hd))
  rw [zero_mul,add_zero] at hh
  refine hh.congr' (Eventually.of_forall fun m => ?_)
  have ht := h.pos m
  dsimp only [inflow,rS,R,weight,hotWeight,coldWeight]
  field_simp
  ring

theorem Pair.p_lim (h : Pair τ σ z) (hd : 2 ≤ d) :
    Tendsto (fun m => pS d (τ m) (σ m)) atTop (𝓝 (Leading.p (beta d) z)) := by
  have hh := ((h.exponent (fast d)).div_const 4).add (h.inflow_lim hd)
  refine hh.congr' (Eventually.of_forall fun m => ?_)
  have ht := h.pos m
  dsimp only [inflow,pS,L,weight,hotWeight,coldWeight]
  field_simp
  ring

theorem pS_pos (hd : 2 ≤ d) (ht : 0 < T) (hs : s ≤ T) : 0 < pS d T s :=
  mul_pos (sq_pos_of_pos ht) (L_pos hd (by unfold hotWeight; positivity)
    (by unfold coldWeight; positivity) hs)

#print axioms Pair.r_lim
#print axioms Pair.p_lim

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
