module
public import Sharp.TriEntropy28Band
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

open scoped MatrixOrder
variable {a b c d : ℝ}

namespace Band

theorem cov_cap (h : Band a u l) (hn : 0 < N) (i : Draw N) :
    MatCap (box a) (commonCov (Rotation.root u) l N i) := by
  have hc := h.near
  have hp := (hc.proper hn).spd i
  have hm := (cap_of_order hp (hc.upper_raw hn i)).enlarge h.high_box
  rw [h.chart i]
  intro j k
  rw [rescale_apply,abs_mul,abs_mul]
  have hv := mul_le_mul (h.inv_factor j) (hm j k) (abs_nonneg _)
    (inv_nonneg.mpr h.left.le)
  exact (mul_le_mul hv (h.inv_factor k) (abs_nonneg _)
      (mul_nonneg (inv_nonneg.mpr h.left.le) (by norm_num))).trans_eq
    (by unfold box; ring)

theorem inv_cap (h : Band a u l) (hn : 0 < N) (i : Draw N) :
    MatCap (box a) (commonCov (Rotation.root u) l N i)⁻¹ := by
  have hc := h.near
  have hp := (hc.proper hn).spd i
  have hm := (cap_of_order hp.inv (hc.inv_raw hn i)).enlarge h.low_box
  have hh (j : Fin 3) : |factorAt u j| ≤ 1 := by
    rw [abs_of_pos (factor_pos' h.pos j)]
    exact (h.factors j).2
  rw [h.chart i,inv_rescale h.pos hp]
  intro j k
  rw [lift_apply,abs_mul,abs_mul]
  have hv := mul_le_mul (hh j) (hm j k) (abs_nonneg _) zero_le_one
  rw [one_mul] at hv
  exact (mul_le_mul hv (hh k) (abs_nonneg _) (box_nonneg _)).trans_eq (mul_one _)

theorem plane_onto (σ : Pattern N) : ∃ i, plane N i = σ := by
  refine ⟨(decode N).symm ((fun _ => false),σ),?_⟩
  rw [plane,Equiv.apply_symm_apply]

theorem pattern (h : Band a u l) (hn : 0 < N) (σ : Pattern N) :
    (Q1 (Rotation.root u) l N σ).PosDef ∧
    MatCap (box a) (Q1 (Rotation.root u) l N σ) ∧
    MatCap (box a) (Q1 (Rotation.root u) l N σ)⁻¹ := by
  obtain ⟨i,rfl⟩ := plane_onto σ
  exact ⟨common_spd h.width hn h.frac i,h.cov_cap hn i,h.inv_cap hn i⟩

end Band

#print axioms Band.pattern

end TriEntropy
end
end Landau.Sharp
