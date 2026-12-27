module
public import Sharp.ClockTests
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


/-- The one-time input in the tagged estimate. This does not ask that
the tagged density alone be centered or have the original covariance. -/
structure TagFields (u : Space d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  second : SecondMoments (law u)
  field : ∀ c : Channel d, MemLp (X c u) 2 (law u)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Y V : Ω → Space d} {φ u : Space d → ℝ}

def tagScore (Y : Ω → Space d) (u : Space d → ℝ) (c : Channel d) (p : Ω) :=
  -X c u (Y p)

theorem tagFields_of_prepared (h : Prepared u) : TagFields u := by
  refine ⟨h.smooth,⟨h.velocity⟩,?_⟩
  rintro (i|⟨i,j⟩)
  · exact h.score i
  · exact h.spin i j

theorem TagFields.mem (hu : TagFields u) (hy : MeasurePreserving Y P (law u))
    (c : Channel d) : MemLp (tagScore Y u c) 2 P :=
  ((hu.field c).comp_measurePreserving hy).neg

theorem tag_parts (c : Channel d) (hu : ContDiff ℝ ∞ u)
    (hf : ContDiff ℝ ∞ φ) (hi : Integrable φ (law u)) :
    Cancel u (fun x => X c φ x + X c u x*φ x) := by
  rcases c with i|⟨i,j⟩
  · exact cartesian i hu hf hi
  · exact rotation i j hu hf

variable [IsProbabilityMeasure P]

theorem TagFields.test (hu : TagFields u) (hy : MeasurePreserving Y P (law u))
    (c : Channel d) (hf : ContDiff ℝ ∞ φ) (hi : MemLp φ 2 (law u))
    (hx : Integrable (X c φ) (law u)) :
    Mean P (pairing (law u) (X c φ)) (fun p => φ (Y p)*tagScore Y u c p) := by
  have := clock_map_prob hy
  have hp : Integrable (fun x => X c u x*φ x) (law u) := (hu.field c).integrable_mul hi
  have ha : Integrable (fun x => X c φ x + X c u x*φ x) (law u) := hx.add hp
  have hz := (tag_parts c hu.smooth hf (hi.integrable (by norm_num))).integral hu.smooth ha
  rw [integral_add hx hp] at hz
  have hm : Mean (law u) (pairing (law u) (X c φ)) (fun x => -(X c u x*φ x)) :=
    ⟨hp.neg,by unfold pairing; rw [integral_neg]; linarith only [hz]⟩
  exact (hm.preserving hy).congr fun p => by unfold tagScore;ring

theorem TagFields.scores (hu : TagFields u) (hy : MeasurePreserving Y P (law u)) :
    WeakScores P Y (tagScore Y u) := by
  have := clock_map_prob hy
  refine fun c => ⟨hu.mem hy c, fun n x => ?_⟩
  have hr := (rescaling_reg n).1
  have hs := (rescaling_reg n).2.1
  have ht := Translated.kernel_test x hr hs
  obtain ⟨C,_,hb⟩ := ht.bounded
  have hi : MemLp (kernel (regR n) (regS n) x) 2 (law u) :=
    MemLp.of_bound ht.smooth.continuous.aestronglyMeasurable C
      (ae_of_all _ fun y => hb y)
  have hx := (ht.action c).integrable (law u)
  exact (hu.test hy c ht.smooth hi hx).value.trans
    ((show Mean (law u) (pairing (law u) (X c (kernel (regR n) (regS n) x)))
      (X c (kernel (regR n) (regS n) x)) from ⟨hx,rfl⟩).preserving hy).value.symm

theorem TagFields.zero (hu : TagFields u) (hy : MeasurePreserving Y P (law u))
    (i : Fin d) : Mean P 0 (tagScore Y u (.inl i)) := by
  have := clock_map_prob hy
  have hx : X (.inl i) (fun _ : Space d => (1:ℝ)) = fun _ => 0 :=
    funext (X_const (.inl i) 1)
  have hh := hu.test hy (.inl i) (φ := fun _ => 1) contDiff_const (memLp_const _)
    (by rw [hx]; exact integrable_zero _ _ _)
  simp only [pairing,hx,integral_zero,one_mul] at hh
  exact hh

theorem TagFields.coordinate (hu : TagFields u) (hy : MeasurePreserving Y P (law u))
    (i : Fin d) :
    Mean P 1 (fun p => Y p i*tagScore Y u (.inl i) p) := by
  have := clock_map_prob hy
  have hx : X (.inl i) (fun x : Space d => x i) = fun _ => 1 := by
    funext x
    change D i _ x = (1:ℝ)
    rw [D_coord,ite_eq_left rfl]
  have hh := hu.test hy (.inl i) (φ := fun x => x i) (by fun_prop)
    (hu.second.velocity i) (by rw [hx]; exact integrable_const _)
  simpa only [pairing,hx,integral_const,probReal_univ,one_smul] using hh

#print axioms TagFields.scores
#print axioms TagFields.coordinate

end
end Landau.Sharp
