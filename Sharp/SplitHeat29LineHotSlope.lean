module
public import Sharp.SplitHeat29LineOffset
public import Sharp.SplitHeat29LineCoeffs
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

def uS (d : ℕ) (T s : ℝ) :=
  (U d s (Orbit.clock.u s) (Orbit.clock.c s) ((trialHeat T).speed s) ((trialHeat T).H s)-1)/T

def yS (d : ℕ) (T s : ℝ) := cS T s + dS d T s - aS d T s

theorem Pair.u_lim (h : Pair τ σ z) (hd : 2 ≤ d) :
    Tendsto (fun m => uS d (τ m) (σ m)) atTop
      (𝓝 (Leading.W (beta d) z/Axial.n (order d))) := by
  have hn := n_pos hd
  have hh := (h.c_lim.add (h.d_lim hd)).add
    (((h.ratio.const_mul 15).const_sub 22).div
      (((E_scale hd).comp h.small).const_mul 2) (by positivity))
  rw [show z+Leading.D (beta d) z/Axial.n (order d)+(22-15*z)/(2*(4*Axial.n (order d))) =
      Leading.W (beta d) z/Axial.n (order d) by
    rw [Leading.D,Leading.W,n_eq];field_simp;ring] at hh
  refine hh.congr' (Eventually.of_forall fun m => ?_)
  have ht := h.pos m
  have hs := h.spos m
  have he : 0 < E d (σ m) := Line.gap_pos hd hs
  have hx := (Orbit.clock_valid (τ m)).positive _ (h.sample m)
  change cS (τ m) (σ m) +
      (((Orbit.clock.u (σ m)*g d (σ m)+(trialHeat (τ m)).H (σ m))/E d (σ m)-1/2)/τ m) +
      (22-15*(σ m/τ m))/(2*(E d (σ m)/σ m)) = uS d (τ m) (σ m)
  dsimp only [cS,uS,U,axialN,trialHeat]
  field_simp
  ring

theorem Pair.y_lim (h : Pair τ σ z) (hd : 2 ≤ d) :
    Tendsto (fun m => yS d (τ m) (σ m)) atTop
      (𝓝 (Leading.V (beta d) z/Axial.n (order d))) := by
  have hn := n_pos hd
  have hh := (h.c_lim.add (h.d_lim hd)).sub (h.a_lim hd)
  rw [show z+Leading.D (beta d) z/Axial.n (order d)-Leading.A (beta d) z/Axial.n (order d) =
      Leading.V (beta d) z/Axial.n (order d) by
    rw [Leading.V,n_eq];field_simp] at hh
  exact hh

#print axioms Pair.u_lim
#print axioms Pair.y_lim

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
