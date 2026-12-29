module
public import Sharp.March29Grid
public import Sharp.Vista29Strip
public import Sharp.Trace29SwayBridge
public import Sharp.Sway29Change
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

def units (k : Fin d) (δ t : ℝ) (b : Fin d) :=
  if b = k then chartUnit d δ t else Real.sqrt (cap d δ t)

def stretch (k : Fin d) (δ t : ℝ) (b : Fin d) :=
  (units k δ t b)⁻¹

theorem cap_pos (hd : 4 ≤ d) (ht : 0 < t) (hδ : δ ∈ Icc 0 (scale t)) :
    0 < cap d δ t := by
  have hj := (Rectangle.small hd).1
  have hu := Vista.damp_pos (1+beta d) t
  have hs := Rectangle.positive ht
  exact lt_of_lt_of_le (by positivity) (Vista.cap_lower hd ht hδ)

theorem units_pos (hd : 4 ≤ d) (ht : 0 < t) (hδ : δ ∈ Icc 0 (scale t))
    (k b : Fin d) : 0 < units k δ t b := by
  unfold units
  split
  · exact Vista.unit_pos hd ht hδ
  exact Real.sqrt_pos.mpr (cap_pos hd ht hδ)

theorem stretch_pos (hd : 4 ≤ d) (ht : 0 < t) (hδ : δ ∈ Icc 0 (scale t))
    (k b : Fin d) : 0 < stretch k δ t b :=
  inv_pos.mpr (units_pos hd ht hδ k b)

theorem change_precision (hL : ∀ b, 0 < L b) (hQ : Q.PosDef) (k : Fin d) :
    L k * (changeCov L Q)⁻¹ k k * L k = Q⁻¹ k k := by
  have h := congrFun (Sway.change_score hL hQ 0 (Pi.single k 1)) k
  rw [Sway.change_coord,Flex.score,Flex.score,Sway.changeVec,Sway.changeVec,
    Matrix.mulVec_zero,sub_zero,sub_zero,Matrix.mulVec_mulVec,
    Matrix.mulVec_single,Matrix.mulVec_single] at h
  simpa [Matrix.mul_diagonal,mul_assoc] using h

theorem normalized (hd : 4 ≤ d) (ht : 0 < t) (hy : scale t ≤ 1/10)
    (hδ : δ ∈ Icc 0 (scale t)) (k : Fin d)
    (hl : bandClock d δ t • (1 : Mat d) ≤ Q) :
    (changeCov (stretch k δ t) Q).PosDef ∧
    (changeCov (stretch k δ t) Q)⁻¹ k k ≤ 1 := by
  have he := Vista.normalized_precision hd ht hy hδ
  have hu := Vista.unit_pos hd ht hδ
  have hp := (sq_pos_of_pos hu).trans_le he
  have hQ : Q.PosDef := by
    have ha := Matrix.PosDef.posSemidef_add (Matrix.le_iff.mp hl) (Matrix.PosDef.one.smul hp)
    rwa [sub_add_cancel] at ha
  have hb := Trace29.inverse_entry_le_of_floor Q _ k hQ hp hl
  have hs := stretch_pos hd ht hδ k
  refine ⟨Sway.change_spd hs hQ, ?_⟩
  rw [← change_precision hs hQ k] at hb
  have hc : stretch k δ t k = (chartUnit d δ t)⁻¹ := by simp [stretch,units]
  rw [hc] at hb
  have hf := hb.trans (one_div_le_one_div_of_le (sq_pos_of_pos hu) he)
  field_simp at hf
  exact hf

#print axioms change_precision
#print axioms normalized

end Arch
end
end Landau.Sharp
