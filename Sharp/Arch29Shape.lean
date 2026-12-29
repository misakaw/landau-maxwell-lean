module
public import Sharp.Arch29Spin
public import Sharp.Arch29Label
public import Sharp.Rim29Affine
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Arch
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Vista (clock damp cap normFactor chartUnit price Strip)
variable {T t r s u v ξ δ : ℝ} {i : ℕ} {g : Grid T}
open Flex (Mat)
open Sway (Track changeCov changeVec)
open scoped Matrix MatrixOrder
variable {x z L : Space d} {k : Fin d} {Q : Mat d}
open Branch Stage Roll
open Rim (Orth orbit later)
open Trace29 (pathHeatStep pathDriftStep rotatedFamily physicalStepVariance)
variable (m : Mesh d T) (k : Fin d) (w : m.Words)

def heat (δ ξ : ℝ) (i : Fin m.grid.size) (b : Fin d) :=
  physicalStepVariance k (pathHeatStep (time ξ) (τ d m.grid ξ) i)
    (pathDriftStep (beta d) (time ξ) (τ d m.grid ξ) i)
    (amount T δ ξ) (beta d) 0 0 b

def raw (δ ξ : ℝ) := rotatedFamily (tail m k w ξ) (heat m k δ ξ)

theorem heat_self (hd : 4 ≤ d) (hT : 0 < T) (δ : ℝ) :
    heat m k δ (scale T) = Rim.variance k m.grid δ 0 0 := by
  have he : τ d m.grid (scale T) = m.grid.time := funext fun _ => warp_self hd hT _
  funext i b
  rw [heat,he,time_scale,amount_self hT]
  rfl

theorem raw_self (hd : 4 ≤ d) (hT : 0 < T) (δ : ℝ) :
    raw m k w δ (scale T) =
      rotatedFamily (Rim.Path.O m k w) (Rim.variance k m.grid δ 0 0) := by
  rw [raw,heat_self m k hd hT,tail_self m k w hd hT]

theorem raw_floor (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc 0 (scale T))
    (hξ : ξ ∈ Ioo (0:ℝ) 1) (hy : ξ ≤ 1/10) :
    bandClock d (amount T δ ξ) (time ξ) • (1 : Mat d) ≤ raw m k w δ ξ := by
  let f := warped hd hT hξ m.grid
  have hd' : 2 ≤ d := by omega
  have hδ' := amount_mem hT hδ hξ
  have hh : amount T δ ξ ∈ Icc (0:ℝ) (1/10) :=
    ⟨hδ'.1,hδ'.2.trans (by rwa [scale_time hξ.2])⟩
  have ha (b : Fin d) : |(0 : Space d) b| ≤ amount T δ ξ := by simpa using hδ'.1
  exact Trace29.physical_path_band_floor (tail m k w ξ) k (Rim.weight f)
    (Rim.drift d f) (amount T δ ξ) (beta d) 0 0 (time ξ) (tail_orth m k w hd' ξ)
    (Rim.weight_total f) (Rim.drift_total hd' f)
    (Rim.step_lower hd' hh ha (by constructor <;> norm_num) k f)

def spread (δ ξ : ℝ) := changeCov (scaleAt k T δ ξ) (raw m k w δ ξ)

theorem spread_normalized (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc 0 (scale T))
    (hξ : ξ ∈ Ioo (0:ℝ) 1) (hy : ξ ≤ 1/10) :
    (spread m k w δ ξ).PosDef ∧ (spread m k w δ ξ)⁻¹ k k ≤ 1 :=
  normalized hd (time_pos hξ) (by rwa [scale_time hξ.2])
    (amount_mem hT hδ hξ) k (raw_floor m k w hd hT hδ hξ hy)

def output (x : Space d) (δ ξ : ℝ) :=
  Real.exp (-time ξ) •
    (orbit (turns m k w ξ) m.grid.size *ᵥ start T δ k x ξ)

theorem output_self (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc 0 (scale T))
    (x : Space d) :
    output m k w x δ (scale T) = (m.finalNode k x w).1.m := by
  rw [output,turns_self m k w hd hT,start_self hd hT hδ,time_scale,Rim.Path.mean]

def point (x : Space d) (δ ξ : ℝ) :=
  changeVec (scaleAt k T δ ξ) (output m k w x δ ξ) + subtract T δ k x ξ

#print axioms raw_floor
#print axioms spread_normalized
#print axioms output_self

end Arch
end
end Landau.Sharp
