module

public import Landau.WalkLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration

@[expose] public section

/-! An explicit probability space for all finite-noise chains driven by
the same sequence of independent, uniformly distributed choices. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


instance channelMeasurableSingleton : MeasurableSingletonClass (Channel d) := by
  constructor
  rintro (i|p)
  · simpa only [Set.image_singleton] using
      (MeasurableSet.inl_image (β := Fin d × Fin d) (measurableSet_singleton i))
  · simpa only [Set.image_singleton] using
      (MeasurableSet.inr_image (α := Fin d) (measurableSet_singleton p))

abbrev Seed (d : ℕ) := ℕ → Event d

def die (d : ℕ) : Measure (Event d) :=
  ENNReal.ofReal (Fintype.card (Event d) : ℝ)⁻¹ • Measure.sum fun u => Measure.dirac u

instance die_prob (d : ℕ) [NeZero d] : IsProbabilityMeasure (die d) := by
  have h := push_prob (μ := Measure.dirac ()) (F := fun i : Event d => fun _ : Unit => i)
    (fun _ => measurable_const)
  simp only [push,Measure.map_dirac] at h
  exact h

variable [NeZero d]

def toss (d : ℕ) [NeZero d] : Measure (Seed d) :=
  Measure.infinitePi fun _ : ℕ => die d

instance toss_prob (d : ℕ) [NeZero d] : IsProbabilityMeasure (toss d) := by
  unfold toss
  infer_instance

theorem iid (d : ℕ) [NeZero d] :
    iIndepFun (fun i (w : Seed d) => w i) (toss d) :=
  iIndepFun_infinitePi (P := fun _ : ℕ => die d)
    (X := fun _ : ℕ => (id : Event d → Event d)) (fun _ => measurable_id)

omit [NeZero d] in
def Past {E : Type*} (k : ℕ) (f : Seed d → E) : Prop :=
  ∀ w w' : Seed d, (∀ i, i < k → w i = w' i) → f w = f w'

namespace Past

variable {E F : Type*} {f : Seed d → E} {g : Seed d → F}

omit [NeZero d] in
theorem mono (h : Past k f) (hkl : k ≤ l) : Past l f :=
  fun w w' he => h w w' fun i hi => he i (hi.trans_le hkl)

omit [NeZero d] in
theorem pair (h : Past k f) (j : Past k g) : Past k (fun w => (f w,g w)) :=
  fun w w' he => Prod.ext (h w w' he) (j w w' he)

omit [NeZero d] in
theorem comp (h : Past k f) (G : E → F) : Past k (fun w => G (f w)) :=
  fun w w' he => congrArg G (h w w' he)

theorem factor (h : Past k f) :
    ∃ g : (↥(Finset.range k) → Event d) → E, f = g ∘ (Finset.range k).restrict := by
  let i : Event d := Classical.arbitrary _
  let ext (p : ↥(Finset.range k) → Event d) : Seed d :=
    fun j => if hj : j ∈ Finset.range k then p ⟨j,hj⟩ else i
  refine ⟨fun p => f (ext p),funext fun w => h w _ ?_⟩
  intro j hj
  simp [ext,hj,Finset.restrict]

theorem meas [MeasurableSpace E] (h : Past k f) : Measurable f := by
  obtain ⟨p,rfl⟩ := h.factor
  exact (measurable_of_finite p).comp (Finset.measurable_restrict _)

theorem int [NormedAddCommGroup E] (h : Past k f) : Integrable f (toss d) := by
  obtain ⟨p,rfl⟩ := h.factor
  exact (Integrable.of_finite (f := p) (μ := (toss d).map (Finset.range k).restrict)).comp_measurable
    (Finset.measurable_restrict _)

theorem indep [MeasurableSpace E] (h : Past k f) : IndepFun f (fun w => w k) (toss d) := by
  obtain ⟨p,rfl⟩ := h.factor
  have hi := (iid d).indepFun_finset (Finset.range k) {k} (by simp) (fun i => measurable_pi_apply i)
  let ev := fun r : ↥({k} : Finset ℕ) → Event d => r ⟨k,by simp⟩
  exact hi.comp (measurable_of_finite p) (measurable_of_finite ev)

theorem map_update [MeasurableSpace E] [MeasurableSpace F]
    (h : Past k f) {T : Event d → E → F} (hT : ∀ i, Measurable (T i)) :
    (toss d).map (fun w => T (w k) (f w)) = push T ((toss d).map f) := by
  let G : E × Event d → F := fun p => T p.2 p.1
  have hg : Measurable G := measurable_from_prod_countable_left hT
  have hp := h.indep.map_prod_eq_prod_map_map h.meas.aemeasurable
    (measurable_pi_apply k).aemeasurable
  have hi : (toss d).map (fun w => w k) = die d :=
    Measure.infinitePi_map_eval (fun _ : ℕ => die d) k
  change (toss d).map (G ∘ fun w => (f w,w k)) = _
  rw [← Measure.map_map hg (h.meas.prodMk (measurable_pi_apply k)),hp,hi,die,
    Measure.prod_smul_right,Measure.prod_sum_right,Measure.map_smul _ hg.aemeasurable,
    Measure.map_sum hg.aemeasurable,push]
  congr 2
  funext i
  rw [Measure.prod_dirac,Measure.map_map hg (show Measurable (fun x : E => (x,i)) by fun_prop)]
  rfl

theorem average {H : Seed d → Event d → ℝ} (h : Past k H) :
    (∫ w, H w (w k) ∂toss d) = ∫ w, uniform (H w) ∂toss d := by
  have hh : Past (k+1) (fun w => H w (w k)) := by
    intro w v hw
    dsimp only
    rw [h w v (fun i hi => hw i (by omega)),hw k (by omega)]
  have hm : Measurable (fun f : Event d → ℝ => uniform f) := by
    unfold uniform
    fun_prop
  have hi (i : Event d) : Integrable (fun f : Event d → ℝ => f i) ((toss d).map H) := by
    rw [integrable_map_measure (measurable_pi_apply i).aestronglyMeasurable h.meas.aemeasurable]
    exact (h.comp (fun p => p i)).int
  have he := h.map_update (T := fun i (f : Event d → ℝ) => f i) measurable_pi_apply
  calc
    _ = ∫ x, x ∂(toss d).map (fun w => H w (w k)) :=
      (integral_map hh.meas.aemeasurable measurable_id.aestronglyMeasurable).symm
    _ = _ := by
      rw [he,integral_push (fun i => measurable_pi_apply i)
        (show Measurable (fun x : ℝ => x) from measurable_id) hi,
        integral_map h.meas.aemeasurable hm.aestronglyMeasurable]

end Past

end
end Landau.Velocity.Walk
