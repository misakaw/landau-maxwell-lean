module
public import Sharp.SplitHeat29TangentSum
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

theorem hot_temp (hd : 2 ≤ d) (μ : Measure (Space d)) (k : Fin d) (s : ℝ) :
    clockTemp μ s k = Line.cap d s+Line.base d s-
      order d*thermalFactor d s*diffusivity μ k := by
  rw [clockTemp,axis_val hd μ k]
  unfold Line.cap Line.base Axial.cap massB
  ring

theorem cold_temp (μ : Measure (Space d)) (i : Fin d) (s : ℝ) :
    clockTemp μ s i = E d s+thermalFactor d s*Velocity.diagonal μ i := by
  unfold clockTemp E
  ring

theorem hot_M (μ : Measure (Space d)) (k : Fin d) (s : ℝ) :
    prescribed μ s k = E d s+diffusivity μ k*thermalFactor d s := by
  unfold prescribed E
  ring

theorem cold_M (hd : 2 ≤ d) (μ : Measure (Space d)) (i : Fin d) (s : ℝ) :
    prescribed μ s i = M d s+(-beta d*thermalFactor d s)*Velocity.diagonal μ i := by
  have hq := order_pos hd
  unfold prescribed M beta diffusivity
  rw [show (d:ℝ) = order d+1 by simp [order] ]
  field_simp
  ring

theorem hot_mean (hd : 2 ≤ d) (μ : Measure (Space d)) (k : Fin d) (s : ℝ) :
    meanSq μ s k = Line.base d s+Bh d s*diffusivity μ k := by
  rw [meanSq,axis_val hd μ k,Line.base,massB,unit_eq]
  unfold Bh Bc
  ring

theorem cold_mean (μ : Measure (Space d)) (i : Fin d) (s : ℝ) :
    meanSq μ s i = Bc s*Velocity.diagonal μ i := rfl

theorem hot_var (hd : 2 ≤ d) (μ : Measure (Space d)) (k : Fin d) (s : ℝ) :
    clockVar μ s k = Line.cap d s+Vh d s*diffusivity μ k := by
  change clockTemp μ s k-meanSq μ s k = _
  rw [hot_temp hd,hot_mean hd,Vh,Bh]
  ring

theorem cold_var (μ : Measure (Space d)) (i : Fin d) (s : ℝ) :
    clockVar μ s i = E d s+Vc d s*Velocity.diagonal μ i := by
  change clockTemp μ s i-meanSq μ s i = _
  rw [cold_temp,cold_mean,Vc]
  ring

theorem hot_H (hd : 2 ≤ d) (μ : Measure (Space d)) (k : Fin d) (s : ℝ) :
    clockVarHalf μ s k = H d s+Hh d s*diffusivity μ k := by
  have hq := order_pos hd
  rw [clockVarHalf,hot_temp hd,axis_val hd μ k,rel_eq hd]
  unfold H Hh g speed Vh Bc Line.cap Axial.cap Line.base massB
  rw [unit_eq]
  unfold Axial.n
  field_simp
  ring

theorem cold_H (hd : 2 ≤ d) (μ : Measure (Space d)) (i : Fin d) (s : ℝ) :
    clockVarHalf μ s i = g d s+Hc d s*Velocity.diagonal μ i := by
  rw [clockVarHalf,cold_temp,rel_eq hd]
  unfold Hc g speed Vc Bc Axial.n beta E
  ring

#print axioms hot_H
#print axioms cold_H

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
