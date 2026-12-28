module
public import Sharp.MovingFrame28
public import Sharp.SmallKinematic28
public import Sharp.TagBranchSolution28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Moving

open Landau.Velocity.Atom

variable {j i k : Fin d} {v w : Space d}


variable {δ : ℝ}

theorem width_upper (hd : 2 ≤ d) (ht : 0 < t) (hR : 1/2 ≤ thermalFactor d t)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (j i : Fin d) :
    Landau.Velocity.Atom.width (frame j) t i ^ 2 * Small.upper d j δ t i ≤ 2 := by
  rw [width_eq hd,Small.upper]
  by_cases hi : i = j
  · rw [ite_eq_left hi,ite_eq_left hi,← mul_div_assoc,mul_one,
      div_le_iff₀ (bandClock_pos_of_pos hd hδ hδ' ht)]
    have hL : 2 ≤ relaxationRate d * thermalFactor d t :=
      (show (2:ℝ) ≤ 4*(1/2) by norm_num).trans
        (mul_le_mul (relaxationRate_ge_four hd) hR (by norm_num) (relaxationRate_pos hd).le)
    have hD := (show 0 ≤ 2*t*thermalFactor d t by
      exact mul_nonneg (by positivity) (thermalFactor_pos d t).le).trans (Chord.drift_floor hd ht.le)
    rw [Chord.band_expansion]
    linarith only [mul_le_mul_of_nonneg_right hL (sq_nonneg t),
      Chord.fisher_floor hd ht.le,mul_nonneg hδ hD,sq_nonneg t]
  rw [ite_eq_right hi,ite_eq_right hi,Real.sq_sqrt ht.le,← mul_div_assoc,
    div_le_iff₀ (Chord.upper_pos hd ht)]
  have hn : 1 ≤ (d:ℝ)/order d := by
    rw [le_div_iff₀ (order_pos hd)]
    unfold order
    linarith
  have hh := mul_le_mul hn hR (by norm_num) (zero_le_one.trans hn)
  linarith only [Chord.upper_floor hd ht.le,mul_le_mul_of_nonneg_right hh ht.le]

variable [NeZero d] {ι : Type*} [Fintype ι] {A : Cloud ι d}

/-- The Fisher bound in the anisotropic frame is uniform over all labels,
even those whose masses tend to zero. -/
theorem tag_score (hd : 2 ≤ d) (hs : Standard A.start) (ht : 0 < t)
    (hR : 1/2 ≤ thermalFactor d t)
    (hδ : MinDiffusion A.start (diffusivity A.start j)) (k : ι) :
    ∃ u, Prepared u ∧ tagFlow A k t = law u ∧
      ∀ i, Landau.Velocity.Atom.width (frame j) t i ^ 2 * info u i ≤ 2 := by
  obtain ⟨hβ,hβ',hu⟩ := chord_top hd hs hδ
  have hp := (tag_prepared hd hs hδ ht k).1
  have he : tagFlow A k t = law (tagLogKernel A (diffusivity A.start j) t k) :=
    tag_branch_identify hd hs hδ (fun l => tag_branch_derivative hd hs hδ (A.z l)) ht k
  refine ⟨_,hp,he,fun i => ?_⟩
  have hh := (chord_tag_info hd hs hδ hβ hβ' hu ht k i hp he).trans
    (Small.upper_majorizes hd hs ht hδ rfl i)
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans
    (width_upper hd ht hR hδ.1 hδ.2.1 j i)

#print axioms tag_score

end Moving

end
end Landau.Sharp
