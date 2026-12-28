module
public import Sharp.BlurTangent28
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

variable {Y Z : Sample d → Space d}


open scoped Classical

def U (A : Cloud ι d) (Y : Sample d → Space d) (u : ι → Space d → ℝ)
    (i : Fin d) (p : Sample d) : ℝ :=
  if h : ∃ k, A.z k = p.1.2 then tagScore Y (u h.choose) (.inl i) p else 0

theorem pin (E : Experiment d) (A : Cloud ι d) (k : ι) (hb : 0 < b) :
    ∀ᵐ p ∂sectionLaw E A k b, p.1.2 = A.z k :=
  (section_fst E A k hb).quasiMeasurePreserving.ae (tag_atom_ae E A k)

theorem score_ae (E : Experiment d) (A : Cloud ι d) (k : ι) (hb : 0 < b)
    (Y : Sample d → Space d) (u : ι → Space d → ℝ) (i : Fin d) :
    U A Y u i =ᵐ[sectionLaw E A k b] tagScore Y (u k) (.inl i) := by
  filter_upwards [pin E A k hb] with p hp
  have he : ∃ l, A.z l = p.1.2 := ⟨k,hp.symm⟩
  rw [U,dite_eq_left_of_eq_true (eq_true he),A.distinct (he.choose_spec.trans hp)]

def Fields (E : Experiment d) (A : Cloud ι d) (b : ℝ)
    (Y : Sample d → Space d) (u : ι → Space d → ℝ) : Prop :=
  0 < b ∧ ∀ k, TagFields (u k) ∧ MeasurePreserving Y (sectionLaw E A k b) (law (u k))

theorem Interpolation.family (H : Interpolation ρ A.start a δ)
    (E : Experiment d) (hδ : 0 < δ) (ht : 0 < t) (hu : TagLogs A t u) :
    Fields E A (δ*scale t) (output E ρ a t) u :=
  ⟨mul_pos hδ (scale_range ht).1,fun k => ⟨(hu k).1,H.fields E k hδ ht hu⟩⟩

theorem Fields.mem (h : Fields E A b Y u) (i : Fin d) :
    MemLp (U A Y u i) 2 (space E A.start b) :=
  sample_mem h.1 fun k =>
    ((h.2 k).1.mem (h.2 k).2 _).ae_eq (score_ae E A k h.1 Y u i).symm

theorem Fields.coordinate (h : Fields E A b Y u) (i : Fin d) :
    Mean (space E A.start b) 1 (fun p => U A Y u i p * Y p i) := by
  refine average_const h.1 fun k => ?_
  have := section_prob E A k h.1
  have hp := (h.2 k).1.coordinate (h.2 k).2 i
  have he : (fun p => Y p i * tagScore Y (u k) (.inl i) p) =ᵐ[sectionLaw E A k b]
      (fun p => U A Y u i p * Y p i) := by
    filter_upwards [score_ae E A k h.1 Y u i] with p hp
    rw [hp,mul_comm]
  exact ⟨hp.integrable.congr he,(integral_congr_ae he.symm).trans hp.value⟩

theorem Fields.orthogonal (h : Fields E A b Y u) (i : Fin d) (f : Space d → ℝ) :
    Mean (space E A.start b) 0 (fun p => U A Y u i p * f p.1.2) := by
  refine average_const h.1 fun k => ?_
  have := section_prob E A k h.1
  have hp := ((h.2 k).1.zero (h.2 k).2 i).scale (f (A.z k))
  rw [mul_zero] at hp
  have he : (fun p => f (A.z k)*tagScore Y (u k) (.inl i) p) =ᵐ[sectionLaw E A k b]
      (fun p => U A Y u i p * f p.1.2) := by
    filter_upwards [pin E A k h.1,score_ae E A k h.1 Y u i] with p hp hh
    rw [hp,hh,mul_comm]
  exact ⟨hp.integrable.congr he,(integral_congr_ae he.symm).trans hp.value⟩

theorem Fields.energy (h : Fields E A b Y u) (i : Fin d) :
    Mean (space E A.start b) (tagInfo A u i) (fun p => (U A Y u i p)^2) := by
  refine average_sample (v := fun k => info (u k) i) h.1 fun k => ?_
  have hp := (mean_energy ((h.2 k).1.field (.inl i))).preserving (h.2 k).2
  have he : (fun p => (X (.inl i) (u k) (Y p))^2) =ᵐ[sectionLaw E A k b]
      (fun p => (U A Y u i p)^2) := by
    filter_upwards [score_ae E A k h.1 Y u i] with p hp
    rw [hp,tagScore,neg_sq]
  exact ⟨hp.integrable.congr he,(integral_congr_ae he.symm).trans hp.value⟩

#print axioms Fields.energy
#print axioms Fields.orthogonal

end Blur

end
end Landau.Sharp
