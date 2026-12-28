module
public import Sharp.BlurPenalty28
public import Sharp.BlurScore28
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

variable (H : Interpolation ρ A.start a δ)
include H


theorem Interpolation.section_innovation (E : Experiment d) (k : ι)
    (hδ : 0 < δ) (ht : 0 < t) (hu : TagLogs A t u) (i : Fin d) :
    Mean (sectionLaw E A k (δ*scale t)) (δ*scale t * info (u k) i)
      (fun p => U A (output E ρ a t) u i p * p.2 i) := by
  have := clock_atAtom_prob E A k
  have hb := mul_pos hδ (scale_range ht).1
  let R := tagLaw ρ (a⁻¹ • A.z k) 1 t
  have hy := reading E A k H.dim H.ref a ht
  have hp : IsProbabilityMeasure R := clock_map_prob hy
  have hm : SecondMoments R :=
    (CommonLinear.prescribed_law H.dim H.ref (dirac_second (a⁻¹ • A.z k))
      zero_lt_one).second t ht.le
  have he : u k = logMix R a (δ*scale t) :=
    logMix_eq_of_law_eq hp hm a hb (hu k).1.smooth
      ((hu k).2.symm.trans (H.positive hδ _ ht))
  have hg := score_noise_mean hp hm hy a hb i
  rw [← he] at hg
  have h : (fun p => U A (output E ρ a t) u i p * p.2 i) =ᵐ[sectionLaw E A k (δ*scale t)]
      (fun p => (-D i (u k) (observe (signal E ρ a t) a p))*p.2 i) := by
    filter_upwards [score_ae E A k hb (output E ρ a t) u i] with p hh
    rw [hh]
    rfl
  exact ⟨hg.integrable.congr h.symm,(integral_congr_ae h).trans hg.value⟩

theorem Interpolation.innovation (E : Experiment d)
    (hδ : 0 < δ) (ht : 0 < t) (hu : TagLogs A t u) :
    Innovation E A (δ*scale t) (output E ρ a t) u := by
  intro i
  have hg := average_sample (v := fun k => δ*scale t * info (u k) i)
    (mul_pos hδ (scale_range ht).1) (fun k => H.section_innovation E k hδ ht hu i)
  apply hg.change_value
  rw [tagInfo,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

#print axioms Interpolation.innovation

end Blur

end
end Landau.Sharp
