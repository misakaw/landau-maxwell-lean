module
public import Sharp.SplitHeat29TangentReference
public import Sharp.SplitHeat29TangentMask
public import Sharp.SplitHeat29TangentData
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

def input (μ : Measure (Space d)) (k : Fin d) (T s : ℝ) (i : Fin d) :=
  Orbit.clock.c s*prescribed μ s i +
    Orbit.clock.u s*Orbit.N (gauge T (diffusivity μ k)) (scheme μ k T) k s i

theorem drift_point (hd : 2 ≤ d) (F : Space d) (i : Fin d) :
    Velocity.driftRate F (order d) i = 4*Axial.n (order d)*(1-F i) := by
  have hq := order_pos hd
  rw [Velocity.driftRate,show (d:ℝ) = order d+1 by simp [order] ]
  unfold Axial.n
  field_simp

theorem input_eq (hd : 2 ≤ d) (μ : Measure (Space d)) (k : Fin d) (T s : ℝ) (i : Fin d) :
    input μ k T s i = Orbit.clock.c s*prescribed μ s i +
      Orbit.clock.u s*(4*Axial.n (order d)*(1-prescribed μ s i)+
        ((gauge T (diffusivity μ k)).demand k s i+
          flux k (axis k (hotP d T s) (coldP d T s)) ((gauge T (diffusivity μ k)).diff s) i)/
          Orbit.clock.u s-2*Orbit.spread k (prescribed μ s) i) := by
  have hm : (scheme μ k T).M = prescribed μ := rfl
  have hn : (scheme μ k T).N s = Velocity.driftRate (prescribed μ s) (order d) := rfl
  rw [input,Orbit.N,Profile.N,hm,hn,scheme_weights,adjusted,drift_point hd]
  rfl

theorem input_hot (hd : 2 ≤ d) (μ : Measure (Space d)) (k : Fin d) (hs : s ∈ Ioc 0 T) :
    input μ k T s k = hotDrive d T s+diffusivity μ k*W d s := by
  have hx := (Orbit.clock_valid T).positive _ hs
  rw [input_eq hd,spread_hot,hot_M,hotDrive,W,drive,axialN]
  simp only [gauge,Profile.demand,two,ite_true,flux,add_zero,g,speed,E]
  field_simp
  ring

theorem input_cold (hd : 2 ≤ d) (hm : Standard μ) (hi : i ≠ k)
    (hs : s ∈ Ioc 0 T) :
    input μ k T s i = coldDrive d T s+
      (Velocity.diagonal μ i*coldSlope d s+diffusivity μ k*coldShift d T s) := by
  have hx := (Orbit.clock_valid T).positive _ hs
  have hp := p_pos hd hs
  have hq := order_pos hd
  rw [input_eq hd,cold_M hd,
    spread_affine hd hm hi (fun i => cold_M hd μ i s),coldDrive,coldSlope,coldShift,
    drive,sideN]
  simp only [gauge,Profile.demand,two,ite_eq_right hi,flux,axis,ite_true,
    Profile.diff,M,g,speed,beta]
  field_simp
  ring

#print axioms input_hot
#print axioms input_cold

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
