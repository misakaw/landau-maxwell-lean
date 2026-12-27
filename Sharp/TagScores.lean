module
public import Sharp.TagSpace
public import Sharp.TagProduction
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


open Landau.Velocity.Atom

variable {ι : Type*} [Fintype ι] [NeZero d] {E : Experiment d} {A : Cloud ι d}
  {Y V : World d → Space d} {u : ι → Space d → ℝ}

/-- One smooth log-density for each conditional law. -/
def TagFamily (E : Experiment d) (A : Cloud ι d) (Y : World d → Space d)
    (u : ι → Space d → ℝ) : Prop :=
  ∀ k, TagFields (u k) ∧ MeasurePreserving Y (A.atAtom E k) (law (u k))

theorem TagFamily.mem (h : TagFamily E A Y u) (k : ι) (c : Channel d) :
    MemLp (tagSystem A Y u c) 2 (A.atAtom E k) :=
  ((h k).1.mem (h k).2 c).ae_eq (tag_system_ae E A Y u c k).symm

theorem TagFamily.scores (h : TagFamily E A Y u) :
    WeakScores (E.P.prod A.start) Y (tagSystem A Y u) := by
  intro c
  refine ⟨tag_mem (fun k => h.mem k c), fun n x => ?_⟩
  let φ := kernel (regR n) (regS n) x
  have ht := Translated.kernel_test x (rescaling_reg n).1 (rescaling_reg n).2.1
  obtain ⟨C,_,hb⟩ := ht.bounded
  let v := fun k => pairing (law (u k)) (X c φ)
  have ha (k : ι) : Mean (A.atAtom E k) (v k)
      (fun p => φ (Y p)*tagSystem A Y u c p) := by
    have := clock_atAtom_prob E A k
    have := clock_map_prob (h k).2
    have hi : MemLp φ 2 (law (u k)) :=
      MemLp.of_bound ht.smooth.continuous.aestronglyMeasurable C (ae_of_all _ fun y => hb y)
    have hh := (h k).1.test (h k).2 c ht.smooth hi ((ht.action c).integrable _)
    have he : (fun p => φ (Y p)*tagScore Y (u k) c p) =ᵐ[A.atAtom E k]
        (fun p => φ (Y p)*tagSystem A Y u c p) := by
      filter_upwards [tag_system_ae E A Y u c k] with p hp
      exact congrArg (φ (Y p) * ·) hp.symm
    exact ⟨hh.integrable.congr he,(integral_congr_ae he.symm).trans hh.value⟩
  have hb' (k : ι) : Mean (A.atAtom E k) (v k) (fun p => X c φ (Y p)) := by
    have := clock_atAtom_prob E A k
    have := clock_map_prob (h k).2
    exact (show Mean (law (u k)) (v k) (X c φ) from
      ⟨(ht.action c).integrable _,rfl⟩).preserving (h k).2
  exact (tag_integral ha).value.trans (tag_integral hb').value.symm

theorem TagFamily.orthogonal (h : TagFamily E A Y u) (i : Fin d) :
    Mean (E.P.prod A.start) 0 (fun p => p.2 i*tagSystem A Y u (.inl i) p) := by
  refine tag_integral_const (fun k => ?_)
  have := clock_atAtom_prob E A k
  have hz := ((h k).1.zero (h k).2 i).scale (A.z k i)
  rw [mul_zero] at hz
  have he : (fun p => A.z k i*tagScore Y (u k) (.inl i) p) =ᵐ[A.atAtom E k]
      (fun p => p.2 i*tagSystem A Y u (.inl i) p) := by
    filter_upwards [tag_atom_ae E A k,tag_system_ae E A Y u (.inl i) k] with p hp hh
    rw [hp,hh]
  exact ⟨hz.integrable.congr he,(integral_congr_ae he.symm).trans hz.value⟩

theorem TagFamily.coordinate (h : TagFamily E A Y u) (i : Fin d) :
    Mean (E.P.prod A.start) 1 (fun p => Y p i*tagSystem A Y u (.inl i) p) := by
  refine tag_integral_const (fun k => ?_)
  have := clock_atAtom_prob E A k
  have hz := (h k).1.coordinate (h k).2 i
  have he : (fun p => Y p i*tagScore Y (u k) (.inl i) p) =ᵐ[A.atAtom E k]
      (fun p => Y p i*tagSystem A Y u (.inl i) p) := by
    filter_upwards [tag_system_ae E A Y u (.inl i) k] with p hh
    rw [hh]
  exact ⟨hz.integrable.congr he,(integral_congr_ae he.symm).trans hz.value⟩

theorem TagFamily.energy (h : TagFamily E A Y u) (c : Channel d) :
    Mean (E.P.prod A.start) (∑ k, A.p k * ∫ x, (X c (u k) x)^2 ∂law (u k))
      (fun p => tagSystem A Y u c p ^ 2) := by
  refine tag_integral (fun k => ?_)
  have hh : Mean (law (u k)) (∫ x, (X c (u k) x)^2 ∂law (u k))
      (fun x => (X c (u k) x)^2) := ⟨((h k).1.field c).integrable_sq,rfl⟩
  refine ⟨(h.mem k c).integrable_sq,Eq.trans ?_ (hh.preserving (h k).2).value⟩
  refine integral_congr_ae ?_
  filter_upwards [tag_system_ae E A Y u c k] with p hp
  rw [hp,tagScore,neg_sq]

#print axioms TagFamily.scores
#print axioms TagFamily.energy

end
end Landau.Sharp
