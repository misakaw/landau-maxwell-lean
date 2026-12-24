module

public import Landau.WalkTight
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

@[expose] public section

/-! Compactness and Kolmogorov extension for finite dimensional laws with
coordinatewise bounded second moments. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {Ω I : Type*} [MeasurableSpace Ω]

noncomputable def reindexFinite (s : Finset I) : (s → ℝ) ≃ Space (Fintype.card s) :=
  Equiv.piCongrLeft' (fun _ : s => ℝ) (Fintype.equivFin s)

@[simp] theorem reindexFinite_apply (s : Finset I) (x : s → ℝ) (j : Fin (Fintype.card s)) :
    reindexFinite s x j = x ((Fintype.equivFin s).symm j) := rfl

theorem r2_reindexFinite (s : Finset I) (x : s → ℝ) :
    r2 (reindexFinite s x) = ∑ i : s, x i ^ 2 := by
  unfold r2
  change ∑ j : Fin (Fintype.card s), (reindexFinite s x j) ^ 2 = _
  rw [show (fun j : Fin (Fintype.card s) => (reindexFinite s x j) ^ 2) =
      (fun j => x ((Fintype.equivFin s).symm j) ^ 2) by rfl]
  exact (Fintype.equivFin s).symm.sum_comp (fun i : s => x i ^ 2)

def finiteLaw (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → I → ℝ)
    (n : ℕ) (s : Finset I) : ProbabilityMeasure (s → ℝ) :=
  P.toProbabilityMeasure.map (fun ω => s.restrict (X n ω))

def finiteSpaceLaw (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → I → ℝ)
    (n : ℕ) (s : Finset I) : ProbabilityMeasure (Space (Fintype.card s)) :=
  P.toProbabilityMeasure.map (fun ω => reindexFinite s (s.restrict (X n ω)))

private theorem measurable_reindexFinite (s : Finset I) :
    Measurable (reindexFinite s) := by
  refine Measurable.of_eval fun j => ?_
  exact measurable_pi_apply ((Fintype.equivFin s).symm j)

private theorem continuous_reindexFinite_symm (s : Finset I) :
    Continuous (reindexFinite s).symm := by
  apply continuous_pi
  intro i
  simpa [reindexFinite] using (continuous_apply ((Fintype.equivFin s) i))

private theorem measurable_reindexFinite_symm (s : Finset I) :
    Measurable (reindexFinite s).symm := by
  refine Measurable.of_eval fun i => ?_
  simpa [reindexFinite] using measurable_pi_apply ((Fintype.equivFin s) i)

theorem finiteLaw_map_reindex (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → I → ℝ) (hX : ∀ n i, Measurable (fun ω => X n ω i))
    (n : ℕ) (s : Finset I) :
    (finiteLaw P X n s).map (reindexFinite s) = finiteSpaceLaw P X n s := by
  apply ProbabilityMeasure.toMeasure_injective
  change (Measure.map (fun ω => s.restrict (X n ω)) P).map (reindexFinite s) =
    Measure.map (fun ω => reindexFinite s (s.restrict (X n ω))) P
  exact Measure.map_map (measurable_reindexFinite s)
    (Measurable.of_eval fun i => hX n i.1)

theorem finiteSpaceLaw_moment_eventually (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → I → ℝ) (hX : ∀ n i, Measurable (fun ω => X n ω i))
    (h2 : ∀ i, ∃ C : ℝ, ∀ᶠ n in refineNat,
      Integrable (fun ω => X n ω i ^ 2) P ∧ (∫ ω, X n ω i ^ 2 ∂P) ≤ C)
    (s : Finset I) :
    ∃ C : ℝ, ∀ᶠ n in refineNat, finiteSpaceLaw P X n s ∈ momentSet (Fintype.card s) C := by
  classical
  let Ccoord : I → ℝ := fun i => Classical.choose (h2 i)
  have hcoord (i : I) : ∀ᶠ n in refineNat,
      Integrable (fun ω => X n ω i ^ 2) P ∧ (∫ ω, X n ω i ^ 2 ∂P) ≤ Ccoord i :=
    Classical.choose_spec (h2 i)
  have hfinite : ∀ᶠ n in refineNat, ∀ i ∈ s,
      Integrable (fun ω => X n ω i ^ 2) P ∧ (∫ ω, X n ω i ^ 2 ∂P) ≤ Ccoord i := by
    rw [Finset.eventually_all]
    exact fun i hi => hcoord i
  let C : ℝ := 1 + ∑ i ∈ s.attach, Ccoord i.1
  refine ⟨C, ?_⟩
  filter_upwards [hfinite] with n hn
  let F : Ω → Space (Fintype.card s) := fun ω => reindexFinite s (s.restrict (X n ω))
  have hF : Measurable F := by
    refine Measurable.of_eval fun j => ?_
    exact hX n ((Fintype.equivFin s).symm j)
  have hsquare : Integrable (fun ω => ∑ i : s, (X n ω i.1) ^ 2) P := by
    exact integrable_finsetSum (s := (Finset.univ : Finset s))
      (f := fun i ω => (X n ω i.1) ^ 2) (fun i hi => (hn i.1 i.2).1)
  have hweight : Integrable (fun ω => weight (F ω)) P := by
    have hsum := hsquare
    have hconst : Integrable (fun _ : Ω => (1 : ℝ)) P := integrable_const 1
    apply (hconst.add hsum).congr
    filter_upwards [] with ω
    simp [F, weight, r2_reindexFinite, Finset.restrict_def]
  have hweightMap : Integrable weight (finiteSpaceLaw P X n s).toMeasure := by
    change Integrable weight (Measure.map F P)
    exact (integrable_map_measure weight_cont.measurable.aestronglyMeasurable
      hF.aemeasurable).2 hweight
  have hweightInt : (∫ y, weight y ∂(finiteSpaceLaw P X n s).toMeasure) =
      1 + ∑ i : s, ∫ ω, (X n ω i.1) ^ 2 ∂P := by
    change (∫ y, weight y ∂Measure.map F P) = _
    calc
      (∫ y, weight y ∂Measure.map F P) = ∫ ω, weight (F ω) ∂P :=
        integral_map hF.aemeasurable weight_cont.measurable.aestronglyMeasurable
      _ = 1 + ∑ i : s, ∫ ω, (X n ω i.1) ^ 2 ∂P := by
        simp only [F, weight, r2_reindexFinite, Finset.restrict_def]
        change (∫ ω, (fun _ : Ω => (1 : ℝ)) ω +
          (fun ω => ∑ i : s, (X n ω i.1) ^ 2) ω ∂P) = _
        rw [integral_add (integrable_const 1) hsquare]
        simp only [integral_const]
        rw [integral_finsetSum (s := (Finset.univ : Finset s))
          (f := fun i ω => (X n ω i.1) ^ 2)]
        · simp
        · intro i hi
          exact (hn i.1 i.2).1
  constructor
  · exact hweightMap
  · rw [hweightInt]
    dsimp [C]
    nlinarith [Finset.sum_le_sum (s := s.attach)
      (fun i hi => (hn i.1 i.2).2)]

theorem exists_finiteSpace_limit (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → I → ℝ) (hX : ∀ n i, Measurable (fun ω => X n ω i))
    (h2 : ∀ i, ∃ C : ℝ, ∀ᶠ n in refineNat,
      Integrable (fun ω => X n ω i ^ 2) P ∧ (∫ ω, X n ω i ^ 2 ∂P) ≤ C)
    (s : Finset I) :
    ∃ q : ProbabilityMeasure (s → ℝ),
      Tendsto (fun n => finiteLaw P X n s) refineNat (𝓝 q) := by
  obtain ⟨C, hC⟩ := finiteSpaceLaw_moment_eventually P X hX h2 s
  obtain ⟨q, hq⟩ := exists_limit (fun n => finiteSpaceLaw P X n s) hC
  refine ⟨q.map (reindexFinite s).symm, ?_⟩
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n => finiteSpaceLaw P X n s) q hq (continuous_reindexFinite_symm s)
  have hident (n : ℕ) :
      finiteLaw P X n s = (finiteSpaceLaw P X n s).map (reindexFinite s).symm := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (fun ω => s.restrict (X n ω)) P =
      (Measure.map (fun ω => reindexFinite s (s.restrict (X n ω))) P).map (reindexFinite s).symm
    symm
    calc
      (Measure.map (fun ω => reindexFinite s (s.restrict (X n ω))) P).map
          (reindexFinite s).symm =
          Measure.map ((reindexFinite s).symm ∘ fun ω => reindexFinite s (s.restrict (X n ω))) P :=
        Measure.map_map (measurable_reindexFinite_symm s)
          ((measurable_reindexFinite s).comp (Measurable.of_eval fun i => hX n i.1))
      _ = Measure.map (fun ω => s.restrict (X n ω)) P := by
        congr 1
        funext ω
        simp
  simpa only [hident] using hm

private theorem continuous_restrict₂ {s t : Finset I} (hst : t ⊆ s) :
    Continuous (Finset.restrict₂ (π := fun _ : I => ℝ) hst : (s → ℝ) → (t → ℝ)) := by
  change Continuous (fun x : s → ℝ => fun i : t => x ⟨i.1, hst i.2⟩)
  exact continuous_pi fun i => continuous_apply (⟨i.1, hst i.2⟩ : s)

private theorem measurable_restrict₂ {s t : Finset I} (hst : t ⊆ s) :
    Measurable (Finset.restrict₂ (π := fun _ : I => ℝ) hst : (s → ℝ) → (t → ℝ)) := by
  refine Measurable.of_eval fun i => ?_
  change Measurable (fun x : s → ℝ => x (⟨i.1, hst i.2⟩ : s))
  exact measurable_pi_apply (⟨i.1, hst i.2⟩ : s)

private theorem measurable_restrict (s : Finset I) :
    Measurable (s.restrict (π := fun _ : I => ℝ) : (I → ℝ) → (s → ℝ)) := by
  refine Measurable.of_eval fun i => ?_
  change Measurable (fun y : I → ℝ => y i.1)
  exact measurable_pi_apply i.1

theorem finiteLaw_restrict (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → I → ℝ) (hX : ∀ n i, Measurable (fun ω => X n ω i))
    (n : ℕ) {s t : Finset I} (hst : t ⊆ s) :
    finiteLaw P X n t =
      (finiteLaw P X n s).map (Finset.restrict₂ (π := fun _ : I => ℝ) hst) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (fun ω => t.restrict (X n ω)) P =
    (Measure.map (fun ω => s.restrict (X n ω)) P).map
      (Finset.restrict₂ (π := fun _ : I => ℝ) hst)
  symm
  calc
    (Measure.map (fun ω => s.restrict (X n ω)) P).map
        (Finset.restrict₂ (π := fun _ : I => ℝ) hst) =
        Measure.map (Finset.restrict₂ (π := fun _ : I => ℝ) hst ∘
          fun ω => s.restrict (X n ω)) P :=
      Measure.map_map (measurable_restrict₂ hst)
        (Measurable.of_eval fun i => hX n i.1)
    _ = Measure.map (fun ω => t.restrict (X n ω)) P := by
      rfl

theorem exists_process_limit (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → I → ℝ) (hX : ∀ n i, Measurable (fun ω => X n ω i))
    (h2 : ∀ i, ∃ C : ℝ, ∀ᶠ n in refineNat,
      Integrable (fun ω => X n ω i ^ 2) P ∧ (∫ ω, X n ω i ^ 2 ∂P) ≤ C) :
    ∃ Q : Measure (I → ℝ), IsProbabilityMeasure Q ∧
      ∀ s : Finset I, ∀ f : (s → ℝ) → ℝ, Continuous f →
        (∃ C, ∀ x, ‖f x‖ ≤ C) →
          Tendsto (fun n => ∫ ω, f (s.restrict (X n ω)) ∂P) refineNat
            (𝓝 (∫ y, f (s.restrict y) ∂Q)) := by
  classical
  let q : ∀ s : Finset I, ProbabilityMeasure (s → ℝ) := fun s =>
    Classical.choose (exists_finiteSpace_limit P X hX h2 s)
  have hq (s : Finset I) :
      Tendsto (fun n => finiteLaw P X n s) refineNat (𝓝 (q s)) :=
    Classical.choose_spec (exists_finiteSpace_limit P X hX h2 s)
  have hproj : MeasureTheory.IsProjectiveMeasureFamily (α := fun _ : I => ℝ)
      (fun s => (q s).toMeasure) := by
    intro s t hts
    change (q t).toMeasure =
      ((q s).map (Finset.restrict₂ (π := fun _ : I => ℝ) hts)).toMeasure
    have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (fun n => finiteLaw P X n s) (q s) (hq s) (continuous_restrict₂ hts)
    have hseq : (fun n => (finiteLaw P X n s).map
          (Finset.restrict₂ (π := fun _ : I => ℝ) hts)) =
        fun n => finiteLaw P X n t := by
      funext n
      exact (finiteLaw_restrict P X hX n hts).symm
    have hm' : Tendsto (fun n => finiteLaw P X n t) refineNat
        (𝓝 ((q s).map (Finset.restrict₂ (π := fun _ : I => ℝ) hts))) := by
      simpa only [← hseq] using hm
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique (hq t) hm')
  let Q : Measure (I → ℝ) :=
    MeasureTheory.projectiveLimit (α := fun _ : I => ℝ) (fun s => (q s).toMeasure) hproj
  have hQLimit : MeasureTheory.IsProjectiveLimit (α := fun _ : I => ℝ) Q
      (fun s => (q s).toMeasure) :=
    MeasureTheory.isProjectiveLimit_projectiveLimit hproj
  have hQprob : IsProbabilityMeasure Q := by
    exact MeasureTheory.isProbabilityMeasure_projectiveLimit hproj
  refine ⟨Q, hQprob, ?_⟩
  intro s f hf hfb
  obtain ⟨C, hC⟩ := hfb
  let bf := BoundedContinuousFunction.ofNormedAddCommGroup f hf C hC
  have hfinite := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hq s) bf
  have hmap (n : ℕ) :
      (∫ y, f y ∂(finiteLaw P X n s).toMeasure) =
        ∫ ω, f (s.restrict (X n ω)) ∂P := by
    change (∫ y, f y ∂Measure.map (fun ω => s.restrict (X n ω)) P) = _
    exact integral_map (Measurable.of_eval fun i => hX n i.1).aemeasurable
      hf.aestronglyMeasurable
  have hlimit :
      (∫ y, f y ∂(q s).toMeasure) = ∫ y, f (s.restrict y) ∂Q := by
    have hMarg : Q.map s.restrict = (q s).toMeasure := hQLimit s
    calc
      (∫ y, f y ∂(q s).toMeasure) = ∫ y, f y ∂Q.map s.restrict := by rw [← hMarg]
      _ = ∫ y, f (s.restrict y) ∂Q :=
        integral_map (measurable_restrict s).aemeasurable hf.aestronglyMeasurable
  have hfinite' : Tendsto
      (fun n => ∫ y, f y ∂(finiteLaw P X n s).toMeasure) refineNat
      (𝓝 (∫ y, f y ∂(q s).toMeasure)) := by
    simpa [bf] using hfinite
  simpa only [hmap, hlimit] using hfinite'

end
end Landau.Velocity.Walk
