module
public import Sharp.PlaneHeat28Data
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneHeat

open PlaneMix PlaneAxis PlaneBox

variable {x y p h₁ h₂ : ℝ}


open Landau.Dynamics Landau.Velocity.Atom
variable {ι : Type*} [Fintype ι] {A : Cloud ι 2} {i j : Fin 2} {ξ : Curve 2}

def errorInfo (A : Cloud ι 2) (t : ℝ) (i : Fin 2) :=
  tagInfo A (tagLogKernel A 0 t) i - 1/clockVar A.start t i

theorem error_range (E : Experiment 2) (ht : 0 < t) (hn : MomentFlow ξ) (he : ξ 0 = A.start)
    (hs : Standard A.start) (hj : diffusivity A.start j < 1) (i : Fin 2) :
    0 ≤ errorInfo A t i ∧ errorInfo A t i ≤ excess (diffusivity A.start i) t := by
  obtain ⟨hδ,hβ⟩ := used_chord hs hj
  have hu : tagInfo A (tagLogKernel A 0 t) i ≤
      chordInfo A.start (diffusivity A.start j) (2-diffusivity A.start j) t i := by
    have h₀ : MinDiffusion A.start 0 :=
      ⟨le_rfl,zero_le_one,hs.diffusivity_nonneg le_rfl⟩
    exact tag_info_bound fun k =>
      chord_tag_info le_rfl hs hδ (by linarith) (by linarith [hδ.1]) hβ ht k i
        (tag_prepared le_rfl hs h₀ ht k).1 (Shift.actual_logs le_rfl hs ht k).2
  have hI : chordInfo A.start (diffusivity A.start j) (2-diffusivity A.start j) t i =
      information (diffusivity A.start i) t := by
    by_cases hi : i=j
    · subst i;exact info_eq _ _ _
    rw [← info_eq,other hs hi,sub_sub_cancel]
    unfold chordInfo
    rw [add_comm,mul_comm]
  refine ⟨sub_nonneg.mpr (Shift.info_lower E hn he hs ht (Shift.actual_logs le_rfl hs ht) i),?_⟩
  rw [errorInfo,excess,variance_eq]
  exact sub_le_sub (hu.trans_eq hI) le_rfl

/-- Choose a zero coefficient for the transverse change of labels.
The independent Gaussian contribution to the temperature derivative
still enters with its sign. -/
theorem finite_price (E : Experiment 2) (ht : 0 < t) (ht' : t ≤ 1/2)
    (hn : MomentFlow ξ) (he : ξ 0 = A.start)
    (H : Blur.Interpolation (Moving.frame j) A.start a b)
    (hj : b = diffusivity A.start j) (B : Space 2) :
    dissipationAt ξ t ≤ ∑ i, Blur.cost H t j i 0 (B i) (tagInfo A (tagLogKernel A 0 t) i) := by
  have hb : 0 ≤ b := hj.symm ▸ H.input.diffusivity_nonneg le_rfl j
  rcases hb.eq_or_lt with h|h
  · subst h
    exact Blur.Plane.endpoint_price E ht H hj hn he _ _
  simpa only [zero_mul,add_zero] using H.estimate E h ht ht' hn he j 0 B

#print axioms error_range
#print axioms finite_price

end PlaneHeat

end
end Landau.Sharp
