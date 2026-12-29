module
public import Sharp.SplitHeat29TangentRow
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

def hotFace (d : ℕ) (t δ q b : ℝ) :=
  quad (hotWeight t) q b (-2*Orbit.clock.u t)
    (Line.cap d t+Vh d t*δ) (Line.base d t+Bh d t*δ)
    (Orbit.clock.u t*(H d t-2*Line.base d t)+(trialHeat t).axial t+Yh d t*δ)

def coldFace (d : ℕ) (t δ q b : ℝ) :=
  quad (coldWeight t) q b (slopeC d t)
    (E d t+Vc d t*δ) (Bc t*δ)
    (Orbit.clock.u t*g d t+(trialHeat t).H t+Yc d t*δ)

def coldTerm (d : ℕ) (t δ z : ℝ) :=
  Orbit.clock.u t*(g d t+Hc d t*z-2*(Bc t*z))+(trialHeat t).H t+
    (Jh d t*δ+Real.exp (-(fast d)*t)*z)/2+
    Orbit.clock.u t*(thermalFactor d t*(z-δ))

theorem coldTerm_diag (hd : 2 ≤ d) (t δ : ℝ) :
    coldTerm d t δ δ = Orbit.clock.u t*g d t+(trialHeat t).H t+Yc d t*δ := by
  rw [coldTerm,Yc,← Jc_eq hd]
  ring

theorem term_hot (hd : 2 ≤ d) (hs : Standard μ) (k : Fin d) (t : ℝ) :
    forceTerm μ k t ((gauge t (diffusivity μ k)).shift k t) k =
      Orbit.clock.u t*(H d t-2*Line.base d t)+(trialHeat t).axial t+
      Yh d t*diffusivity μ k := by
  rw [forceTerm,hot_H hd,hot_mean hd,hot_J hd hs,spread_hot,Yh]
  simp only [Profile.shift,gauge,two,ite_true]
  ring

theorem term_cold (hd : 2 ≤ d) (hs : Standard μ) (hi : i ≠ k) (t : ℝ) :
    forceTerm μ k t ((gauge t (diffusivity μ k)).shift k t) i =
      coldTerm d t (diffusivity μ k) (Velocity.diagonal μ i) := by
  rw [forceTerm,cold_H hd,cold_mean,cold_J hd hs hi,
    spread_affine hd hs hi (fun j => cold_temp μ j t),coldTerm]
  simp only [Profile.shift,gauge,two,ite_eq_right hi]

theorem beta_hot (k : Fin d) (t : ℝ) :
    Orbit.β k (Orbit.clock.u t) (1/2) k = -2*Orbit.clock.u t := by
  simp [Orbit.β,fraction_hot,Ray.side]

theorem beta_cold (hd : 2 ≤ d) (hi : i ≠ k) (t : ℝ) :
    Orbit.β k (Orbit.clock.u t) (1/2) i = slopeC d t := by
  rw [Orbit.β,fraction_cold hd hi,Ray.side,ite_eq_right hi,slopeC]
  unfold Axial.n beta
  ring

#print axioms term_hot
#print axioms term_cold

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
