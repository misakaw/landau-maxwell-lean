module
public import Sharp.BlurRay28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur

open Landau.Dynamics Landau.Velocity.Atom

variable {x y z : Space d} {α β q δ : ℝ}

variable [NeZero d] {E : Experiment d} {ρ : Measure (Space d)}
    {V : World d → Space d} {ι : Type*} [Fintype ι] {A : Cloud ι d}
    {u : ι → Space d → ℝ} {i j : Fin d}


def deform (j : Fin d) (q : ℝ) (z : Space d) := z j • e j + q • Shift.off j z

def sweep (E : Experiment d) (ρ : Measure (Space d)) (a t : ℝ)
    (j : Fin d) (q : ℝ) (p : Sample d) :=
  p.2 + position E ρ a t (p.1.1,deform j q p.1.2)

def side (E : Experiment d) (ρ : Measure (Space d)) (t : ℝ)
    (j : Fin d) (p : Sample d) := Shift.sideResponse E ρ j t p.1

omit [NeZero d] in
theorem deform_one (j : Fin d) (z : Space d) : deform j 1 z = z := by
  simp [deform,Shift.off]

theorem sweep_one (E : Experiment d) (ρ : Measure (Space d)) (a t : ℝ) (j : Fin d) :
    sweep E ρ a t j 1 = output E ρ a t := by
  funext p
  rw [sweep,output,deform_one]

theorem sweep_affine (E : Experiment d) (ρ : Measure (Space d)) (ha : 0 < a)
    (t : ℝ) (j : Fin d) (r q : ℝ) (p : Sample d) :
    sweep E ρ a t j q p - sweep E ρ a t j r p =
      (q-r) • side E ρ t j p := by
  rw [sweep,sweep,position_affine E ρ ha,position_affine E ρ ha]
  simp only [add_sub_add_left_eq_sub,add_sub_add_right_eq_sub]
  exact Shift.clockRay_path E ρ t (p.1.2 j • e j) (Shift.off j p.1.2) r q p.1.1

variable (H : Interpolation ρ A.start a δ)
include H

theorem Interpolation.sweep_law (E : Experiment d) (k : ι) (hδ : 0 < δ)
    (ht : 0 < t) (j : Fin d) (q : ℝ) :
    MeasurePreserving (sweep E ρ a t j q) (sectionLaw E A k (δ*scale t))
      (tagLaw A.start (deform j q (A.z k)) 1 t) := by
  have := clock_atAtom_prob E A k
  let R : World d → Space d := fun p => clockPosition E ρ t (p.1,a⁻¹ • deform j q p.2)
  have hm : Measurable R := by
    have h : Measurable (fun p : World d => (p.1,a⁻¹ • deform j q p.2)) := by
      unfold deform Shift.off
      fun_prop
    exact (clock_meas E ρ t).comp h
  have hy : MeasurePreserving R (A.atAtom E k) (tagLaw ρ (a⁻¹ • deform j q (A.z k)) 1 t) := by
    refine ⟨hm,?_⟩
    rw [Cloud.atAtom_eq,Measure.map_map hm (by fun_prop)]
    exact (point_law E H.dim H.ref (a⁻¹ • deform j q (A.z k)) ht).map_eq
  have := clock_map_prob hy
  rw [H.positive hδ _ ht]
  exact observe_law hy a (mul_pos hδ (scale_range ht).1)

theorem Interpolation.sweep_score (E : Experiment d) (k : ι) (hδ : 0 < δ)
    (ht : 0 < t) (ht' : t ≤ 1/2) (j : Fin d) :
    deriv (Shift.dilation A.start j t (A.z k)) 1 =
      -tangentPair (sectionLaw E A k (δ*scale t))
        (tagScore (output E ρ a t) (tagLogKernel A 0 t k)) (side E ρ t j) := by
  have := section_prob E A k (mul_pos hδ (scale_range ht).1)
  have h := ray_work H.dim H.input ht ((A.z k) j • e j) (Shift.off j (A.z k))
    1 _ (sweep E ρ a t j) (side E ρ t j)
    (Shift.dilation_diff H.dim H.input ht ht' j (A.z k) zero_le_one).hasDerivAt
    (H.sweep_law E k hδ ht j) (sweep_affine E ρ H.pos t j)
  rw [sweep_one,tag_work] at h
  simpa only [Shift.dilation,Shift.off,one_smul,add_sub_cancel,tagLogKernel] using h

#print axioms Interpolation.sweep_score

end Blur

end
end Landau.Sharp
