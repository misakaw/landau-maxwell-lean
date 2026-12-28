module
public import Sharp.ShiftWidth28
public import Sharp.TagBranchSolution28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom


theorem width_upper (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t) (i : Fin d) :
    clockVar μ t i ≤ 4*scale t^2 + 2*diffusivity μ i * scale t := by
  obtain ⟨hl,hu⟩ := width_charges hd ht
  have he : clockVar μ t i =
      1 + order d*thermalFactor d t - d*Real.exp (-2*t)^2 +
        diffusivity μ i*(order d*(Real.exp (-2*t)^2-thermalFactor d t)) := by
    have hq := order_pos hd
    rw [← mul_assoc,diffusivity,div_mul_cancel₀ _ hq.ne']
    unfold clockVar clockTemp order
    ring
  rw [he]
  exact (add_le_add hl (mul_le_mul_of_nonneg_left hu (hs.diffusivity_nonneg hd i))).trans_eq
    (by ring)

variable {ι : Type*} [Fintype ι] {A : Cloud ι d} {u : ι → Space d → ℝ}
    {K : ℝ} {j : Fin d} [NeZero d]

/-- Fisher information of the individual kernels, averaged over their
labels. The displacement of their means does not contribute to the
variance in this Cramer-Rao inequality. -/
theorem info_lower (E : Experiment d) (hv : MomentFlow ν) (he : ν 0 = A.start)
    (hs : Standard A.start) (ht : 0 < t) (hu : TagLogs A t u) (i : Fin d) :
    1 / clockVar A.start t i ≤ tagInfo A u i := by
  have hf := hu.family E hv.dim hs ht
  let Y := clockPosition E A.start t
  let S := fun p => tagSystem A Y u (.inl i) p
  have hx : MemLp (fun p => clockCentered E A.start t p i) 2 (E.P.prod A.start) :=
    (clock_mem E hv he ht i).sub ((clock_label_mem E hs i).const_mul (Real.exp (-2*t)))
  have hp : MemLp (fun p => -S p) 2 (E.P.prod A.start) := (hf.scores (.inl i)).1.neg
  have hl : (∫ p, -S p * clockCentered E A.start t p i ∂E.P.prod A.start) = -1 := by
    simp only [S,Y,neg_mul,integral_neg,hf.center_coordinate i]
  have hsq := residual_score_square_eq (clockVar_pos hv.dim hs ht i).ne' hp hx hl
    (clock_center_variance E hv he ht i).value
  have hi : (∫ p, S p ^ 2 ∂E.P.prod A.start) = tagInfo A u i := by
    dsimp only [S,Y]
    rw [(hf.energy (.inl i)).value]
    exact Finset.sum_congr rfl fun k _ =>
      congrArg (A.p k * ·) (mean_energy ((hu k).1.field (.inl i))).value
  simp only [neg_sq,hi] at hsq
  apply sub_nonneg.mp
  rw [← hsq]
  exact integral_nonneg fun _ => sq_nonneg _

theorem scaled_info (E : Experiment d) (hv : MomentFlow ν) (he : ν 0 = A.start)
    (hs : Standard A.start) (ht : 0 < t) (hu : TagLogs A t u) (hK : 0 ≤ K)
    (hδ : diffusivity A.start j ≤ K*scale t) :
    1/(4+2*K) ≤ scale t^2 * tagInfo A u j := by
  have ha := (scale_range ht).1
  have hb : clockVar A.start t j ≤ (4+2*K)*scale t^2 := by
    refine (width_upper hv.dim hs ht j).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right hδ ha.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (info_lower E hv he hs ht hu j) (sq_nonneg _))
  have hp := clockVar_pos hv.dim hs ht j
  rw [← mul_div_assoc,mul_one]
  exact (div_le_div_iff₀ (by positivity) hp).mpr (by linarith only [hb])

#print axioms width_upper
#print axioms scaled_info

end Shift

end
end Landau.Sharp
