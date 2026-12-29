module
public import Sharp.Arch29Shape
public import Sharp.Trace29Upper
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

theorem raw_upper (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc 0 (scale T))
    (hξ : ξ ∈ Ioo (0:ℝ) 1) :
    raw m k w δ ξ ≤ cap d (amount T δ ξ) (time ξ) • (1 : Mat d) := by
  let f := warped hd hT hξ m.grid
  have hd' : 2 ≤ d := by omega
  have hδ' := amount_mem hT hδ hξ
  have h₀ : 0 ≤ 1-amount T δ ξ := by
    linarith only [hδ'.2,Rectangle.remaining (time ξ)]
  have hh (i : Fin m.grid.size) (b : Fin d) :
      heat m k δ ξ i b ≤ Rim.weight f i + beta d*(1-amount T δ ξ)*Rim.drift d f i := by
    change physicalStepVariance k (Rim.weight f i) (Rim.drift d f i) (amount T δ ξ)
      (beta d) 0 0 b ≤ _
    rw [physicalStepVariance]
    split
    · have hl := (Rim.drift_bounds hd' f i).1
      exact (sub_le_self _ (mul_nonneg h₀ hl)).trans
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (BeamModel.j_pos hd').le h₀) hl))
    simp
  have he : (∑ i : Fin f.size, (Rim.weight f i +
      beta d*(1-amount T δ ξ)*Rim.drift d f i)) = cap d (amount T δ ξ) (time ξ) := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Rim.weight_total f,
      Rim.drift_total hd' f]
    rfl
  rw [← he]
  exact Trace29.rotatedFamily_le_const (ι:=Fin f.size) (tail m k w ξ) (heat m k δ ξ)
    (fun i => Rim.weight f i + beta d*(1-amount T δ ξ)*Rim.drift d f i)
    (tail_orth m k w hd' ξ) hh

theorem widths (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc 0 (scale T))
    (hξ : ξ ∈ Ioo (0:ℝ) 1) (hy : ξ ≤ 1/10) :
    0 < bandClock d (amount T δ ξ) (time ξ) ∧
      bandClock d (amount T δ ξ) (time ξ) ≤ cap d (amount T δ ξ) (time ξ) := by
  have hh := amount_mem hT hδ hξ
  have ht := time_pos hξ
  have hw : scale (time ξ) ≤ 1/10 := by rwa [scale_time hξ.2]
  have hl := (Vista.width_caps hd ht hw hh.1).1.1
  have h₀ : 0 ≤ 1-amount T δ ξ := by linarith only [hh.2,Rectangle.remaining (time ξ)]
  have hj := (Rectangle.small hd).1
  refine ⟨(sq_pos_of_pos (Vista.unit_pos hd ht hh)).trans_le
    (Vista.normalized_precision hd ht hw hh),?_⟩
  have he (u v : ℝ) : scale u - (1-v)*Chord.driftWidth d u = bandClock d v u := by
    simp only [bandClock,Chord.driftWidth,scale,fisherClock]
    ring
  rw [← he,Vista.cap]
  linarith only [mul_nonneg (mul_nonneg hj.le h₀) hl,mul_nonneg h₀ hl]

#print axioms raw_upper
#print axioms widths

end Arch
end
end Landau.Sharp
