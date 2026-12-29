module
public import Sharp.TriEntropy28Inputs
public import Sharp.TriEntropy28Restore
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

open Landau.Dynamics Landau.Velocity.Atom Landau.Velocity.Walk
open Landau.Angular Landau.Sharp.Dual Landau.Sharp.Dual.Prompt
open TriMoment TriMoment.Rotation
variable {ι : Type} [Fintype ι] {A : Cloud ι 3} {μ : Measure (Space 3)}
variable {s t l δ η : ℝ}

variable {p : ι → ℝ} {v : ι → Tag} {u ε : ℝ}

open TriMoment.Angular (angle)
variable {N : ℕ} {z q Q : ℝ}

theorem Data.restore_charge (h : Data p v t s l η) (hn : 0 < N) (hz : z ∈ Icc (0:ℝ) 1) :
    ∑ i, p i * cost N (mixedCov (Rotation.root s) (s*l) η N z) 0
      (mixedSlope (Rotation.root s) η N) ≤ 7/40*(s*l)^2 := by
  rw [h.constant_sum]
  exact h.proper.mixed_cost hn hz

theorem Data.restore_hot (hm : Moments) (h : Data p v t s l η)
    (hr : Ready (Rotation.root s) N) (hz : z ∈ Icc (0:ℝ) 1) :
    (∑ i, p i * restoreHot (Rotation.root s) (s*l) η N (v i) z)^2 ≤ 7/40*(s*l)^2*(69/50*l) := by
  have hc := h.proper.mixed_proper hr.pos hz
  have hs := mixed_symmetric (Rotation.root s) η N
  have hw : Estimates.width (Rotation.root s) ≤ 77/1521 := (width_id h.left).le.trans h.small
  refine h.linear_square (fun _ => hc.cost_nonneg 0 hs) (by norm_num) (fun i => ?_)
    (h.restore_charge hr.pos hz)
  exact hm.axial hc hs (v i).L_nonneg (h.proper.mixed_hot hr.pos hw hz)
    _ _ 0 (hr.vect_second (v i) _) (hr.vect_fourth (v i) _)

theorem Data.restore_side (hm : Moments) (h : Data p v t s l η)
    (hr : Ready (Rotation.root s) N) (hz : z ∈ Icc (0:ℝ) 1) :
    (∑ i, p i * restoreSide (Rotation.root s) (s*l) η N (v i) z)^2 ≤ 7/40*(s*l)^2*(28*s*l) := by
  have hc := h.proper.mixed_proper hr.pos hz
  have hs := mixed_symmetric (Rotation.root s) η N
  refine h.linear_square (fun _ => hc.cost_nonneg 0 hs)
    (mul_nonneg (by norm_num) h.window.pos.le) (fun i => ?_) (h.restore_charge hr.pos hz)
  unfold restoreSide
  refine hm.side hc hs h.window.pos.le (v i).L_nonneg (h.proper.mixed_cold hr hz) _ _ _ ?_
  simp only [cold_norm]
  have hh := hr.shifted_fourth (v i)
  rw [width_id h.left] at hh
  exact hh

theorem Data.return_control (hd : Differential) (hm : Moments) (h : Data p v t s l η)
    (hr : Ready (Rotation.root s) N) (hz : z ∈ Icc (0:ℝ) 1) :
    Pivot.RestoreApprox s l (restore p v s l η N) z :=
  ⟨_,_,h.restore_deriv hd hr.pos hz,h.restore_hot hm hr hz,h.restore_side hm hr hz⟩

#print axioms Data.return_control

end TriEntropy
end
end Landau.Sharp
