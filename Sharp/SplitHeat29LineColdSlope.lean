module
public import Sharp.SplitHeat29LineOffset
public import Sharp.SplitHeat29LinePrices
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

def vS (d : ℕ) (T s : ℝ) :=
  (V d s (Orbit.clock.u s) (Orbit.clock.c s)
    (R d (hotWeight T) (coldWeight T) T s) (L d (hotWeight T) (coldWeight T) T s)
    ((trialHeat T).axial s) ((trialHeat T).H s) ((trialHeat T).D s)-1/2)/T

def feedback (d : ℕ) (T s : ℝ) :=
  -2*beta d*xS T s*g d s+(4-4*(s/T))+2*s*Leading.B (s/T)-
    2*beta d*s*abS T s+4*beta d*(s/T)*abS T s*rS d T s/pS d T s

theorem vS_eq (hd : 2 ≤ d) (hs : s ∈ Ioc 0 T) :
    vS d T s = cS T s + feedback d T s/(2*M d s) := by
  have ht := lt_of_lt_of_le hs.1 hs.2
  have hs' := hs.1
  have hx := (Orbit.clock_valid T).positive _ hs
  have hm := M_pos hd s
  have hq := order_pos hd
  have hl : 0 < L d (hotWeight T) (coldWeight T) T s :=
    L_pos hd (by unfold hotWeight;positivity) (by unfold coldWeight;positivity) hs.2
  unfold vS V sideN cS feedback xS beta Leading.B abS rS pS
  dsimp only [trialHeat]
  field_simp
  ring

theorem Pair.p_pos (h : Pair τ σ z) (hd : 2 ≤ d) : 0 < Leading.p (beta d) z :=
  lt_of_lt_of_le (by norm_num) (Leading.p_ge (j_pos hd).le h.le)

theorem Pair.feedback_lim (h : Pair τ σ z) (hd : 2 ≤ d) :
    Tendsto (fun m => feedback d (τ m) (σ m)) atTop
      (𝓝 (-2*beta d*z*(2*Axial.n (order d))+(4-4*z)+
        4*beta d*z*(-Leading.B z)*(1/12)/Leading.p (beta d) z)) := by
  have ha := ((h.x_lim.const_mul (-2*beta d)).mul (h.g_lim hd)).add
    ((h.ratio.const_mul 4).const_sub 4)
  have hb := (h.s0.const_mul 2).mul ((h.ratio.const_mul 2).const_sub 4)
  have hc := (h.s0.const_mul (2*beta d)).mul h.ab_lim
  have he := (((h.ratio.const_mul (4*beta d)).mul h.ab_lim).mul (h.r_lim hd)).div
    (h.p_lim hd) (h.p_pos hd).ne'
  have hh := (((ha.add hb).sub hc).add he)
  simp only [mul_zero,zero_mul,add_zero,sub_zero] at hh
  exact hh

theorem Pair.v_lim (h : Pair τ σ z) (hd : 2 ≤ d) :
    Tendsto (fun m => vS d (τ m) (σ m)) atTop
      (𝓝 ((Leading.Y (beta d) z-Leading.C (beta d) z/Leading.p (beta d) z)/
        Axial.n (order d))) := by
  have hn := n_pos hd
  have hp := h.p_pos hd
  have hh := h.c_lim.add ((h.feedback_lim hd).div ((h.M_lim hd).const_mul 2) (by positivity))
  rw [show z+(-2*beta d*z*(2*Axial.n (order d))+(4-4*z)+
      4*beta d*z*(-Leading.B z)*(1/12)/Leading.p (beta d) z)/(2*Axial.n (order d)) =
      (Leading.Y (beta d) z-Leading.C (beta d) z/Leading.p (beta d) z)/Axial.n (order d) by
    rw [Leading.Y,Leading.C,n_eq];field_simp;ring] at hh
  exact hh.congr' (Eventually.of_forall fun m => (vS_eq hd (h.sample m)).symm)

#print axioms Pair.v_lim

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
