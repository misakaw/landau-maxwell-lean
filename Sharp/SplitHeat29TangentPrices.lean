module
public import Sharp.SplitHeat29TangentRequest
public import Sharp.SplitHeat29TangentGeometry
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

def localCost (μ : Measure (Space d)) (k : Fin d) (T s : ℝ) (i : Fin d) :=
  axis k (hotP d T s) (coldP d T s) i*(input μ k T s i)^2/(2*prescribed μ s i)+
    beta d*(Orbit.clock.c s)^2/2*
      rowSq (star k) (axis k (hotP d T s) (coldP d T s)) i*clockTemp μ s i

def axInc (d : ℕ) (T s : ℝ) :=
  hotP d T s*((W d s)^2/(2*thermalFactor d s))-
    beta d*(Orbit.clock.c s)^2/2*(order d*coldP d T s)*(order d*thermalFactor d s)

def sideInc (d : ℕ) (T δ s z : ℝ) :=
  coldP d T s*(2*right d T s*(z*coldSlope d s+δ*coldShift d T s)-
    2*((-beta d*thermalFactor d s)*z)*(right d T s)^2+δ^2*spreadCost d T s)+
    beta d*(Orbit.clock.c s)^2/2*hotP d T s*(thermalFactor d s*z)

theorem local_hot (hd : 2 ≤ d) (hm : Standard μ) (k : Fin d) (hs : s ∈ Ioc 0 T) :
    localCost μ k T s k ≤ axial0 d T s+diffusivity μ k*axInc d T s := by
  have hp := perspective (e:=E d s) (Line.gap_pos hd hs.1) (thermalFactor_pos d s)
    (hm.diffusivity_nonneg hd k) (hotDrive d T s) (W d s)
  rw [localCost,input_hot hd μ k hs,hot_M,hot_temp hd,square_row]
  simp only [axis,ite_true,axial0,axInc]
  simp only [div_eq_mul_inv] at hp ⊢
  linarith only [mul_le_mul_of_nonneg_left hp (r_pos hd hs).le]

theorem local_cold (hd : 2 ≤ d) (hm : Standard μ) (hi : i ≠ k)
    (hδ : diffusivity μ k ≤ 1/2) (hs : s ∈ Ioc 0 T) :
    localCost μ k T s i ≤ side0 d T s+
      sideInc d T (diffusivity μ k) s (Velocity.diagonal μ i) := by
  have hu := cold_pos hd hm hi hs.1.le hδ
  rw [cold_M hd] at hu
  have hh := cold_perspective (a:=coldSlope d s+2*beta d*thermalFactor d s*right d T s)
    (b:=coldShift d T s) hu (hm.diag_nonneg i) (Turn.cold_le hd hm hi) (right d T s)
    (Velocity.diagonal μ i*coldSlope d s+diffusivity μ k*coldShift d T s) (by ring)
  rw [← coldDrive_eq hd T s] at hh
  rw [localCost,input_cold hd hm hi hs,cold_M hd,cold_temp,square_row]
  simp only [axis,ite_eq_right hi,side0,sideInc,spreadCost]
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [mul_le_mul_of_nonneg_left hh (p_pos hd hs).le]

#print axioms local_hot
#print axioms local_cold

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
