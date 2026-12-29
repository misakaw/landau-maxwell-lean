module
public import Sharp.Arch29Clock
public import Sharp.Arch29Precision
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

def amount (T δ ξ : ℝ) := (δ/scale T)*ξ

theorem amount_mem (hT : 0 < T) (hδ : δ ∈ Icc 0 (scale T)) (hξ : ξ ∈ Ioo (0:ℝ) 1) :
    amount T δ ξ ∈ Icc 0 (scale (time ξ)) := by
  rw [scale_time hξ.2]
  have hp := Rectangle.positive hT
  exact ⟨mul_nonneg (div_nonneg hδ.1 hp.le) hξ.1.le,
    mul_le_of_le_one_left hξ.1.le ((div_le_one hp).mpr hδ.2)⟩

theorem amount_self (hT : 0 < T) (δ : ℝ) :
    amount T δ (scale T) = δ := div_mul_cancel₀ δ (Rectangle.positive hT).ne'

def unitStart (k : Fin d) (δ t : ℝ) (b : Fin d) :=
  normFactor d δ t * (if b = k then 1 else Real.sqrt (clock (beta d) t))

theorem unitStart_pos (hd : 4 ≤ d) (ht : 0 < t) (hδ : δ ∈ Icc 0 (scale t)) (k b : Fin d) :
    0 < unitStart k δ t b := by
  refine mul_pos (Vista.norm_bounds hd ht hδ).1 ?_
  split
  · exact zero_lt_one
  exact Real.sqrt_pos.mpr (clock_pos hd ht)

/-- A moving label keeps the standardized starting coordinates fixed.
Only the outer endpoint is required to equal the input tag. -/
def start (T δ : ℝ) (k : Fin d) (x : Space d) (ξ : ℝ) (b : Fin d) :=
  unitStart k (amount T δ ξ) (time ξ) b * (x b / unitStart k δ T b)

theorem start_self (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc 0 (scale T))
    (k : Fin d) (x : Space d) : start T δ k x (scale T) = x := by
  funext b
  rw [start,time_scale,amount_self hT,mul_div_cancel₀ _ (unitStart_pos hd hT hδ k b).ne']

def subtract (T δ : ℝ) (k : Fin d) (x : Space d) (ξ : ℝ) (b : Fin d) :=
  if b = k then -(x k / normFactor d δ T) / clock (beta d) (time ξ) else 0

def scaleAt (k : Fin d) (T δ ξ : ℝ) :=
  stretch k (amount T δ ξ) (time ξ)

theorem scaleAt_pos (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc 0 (scale T))
    (hξ : ξ ∈ Ioo (0:ℝ) 1) (k b : Fin d) : 0 < scaleAt k T δ ξ b :=
  stretch_pos hd (time_pos hξ) (amount_mem hT hδ hξ) k b

theorem scaleAt_self (hT : 0 < T) (k : Fin d) (δ : ℝ) :
    scaleAt k T δ (scale T) = stretch k δ T := by
  rw [scaleAt,time_scale,amount_self hT]

#print axioms start_self
#print axioms scaleAt_pos

end Arch
end
end Landau.Sharp
