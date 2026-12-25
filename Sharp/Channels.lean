module
public import Sharp.Mixture
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- A coordinate score can be tested against translated Gaussian polynomials. -/
def CoordinateTests (P : Measure Ω) (Y : Ω → Space d) (S : Fin d → Ω → ℝ) : Prop :=
  ∀ i, Integrable (S i) P ∧ ∀ {x : Space d} {r : ℝ} {f : Space d → ℝ},
    Translated x r f → (∫ ω, f (Y ω) * S i ω ∂P) = ∫ ω, D i f (Y ω) ∂P

def channels (Y : Ω → Space d) (S : Fin d → Ω → ℝ) : Channel d → Ω → ℝ
  | .inl i => S i
  | .inr (i,j) => fun ω => Y ω i * S j ω - Y ω j * S i ω

variable {Y : Ω → Space d} {S : Fin d → Ω → ℝ} {x : Space d} {r : ℝ}
  {f : Space d → ℝ}

theorem coordinate_identity (hy : Measurable Y) (h : CoordinateTests P Y S)
    (hf : Translated x r f) (c : Channel d) :
    (∫ ω, f (Y ω) * channels Y S c ω ∂P) = ∫ ω, X c f (Y ω) ∂P := by
  rcases c with i | ⟨i,j⟩
  · exact (h i).2 hf
  have hi (k l : Fin d) :
      Integrable (fun ω => Y ω k * f (Y ω) * S l ω) P := by
    obtain ⟨C,_,hb⟩ := (hf.coord k).bounded
    exact (h l).1.bdd_mul ((hf.coord k).smooth.continuous.measurable.comp
      hy).aestronglyMeasurable (c := C) (ae_of_all _ fun ω => hb (Y ω))
  let μ := P.map Y
  have ht : MeasurePreserving Y P μ := ⟨hy,rfl⟩
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).mpr inferInstance
  have hj (k l : Fin d) :
      Integrable (fun ω => D l (fun y => y k * f y) (Y ω)) P :=
    ht.integrable_comp_of_integrable (((hf.coord k).partialD l).integrable μ)
  calc
    _ = ∫ ω, Y ω i * f (Y ω) * S j ω - Y ω j * f (Y ω) * S i ω ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        simp only [channels]
        ring
    _ = ∫ ω, D j (fun y => y i * f y) (Y ω) - D i (fun y => y j * f y) (Y ω) ∂P := by
        rw [integral_sub (hi i j) (hi j i),integral_sub (hj i j) (hj j i),
          (h j).2 (hf.coord i),(h i).2 (hf.coord j)]
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        change D j (fun y => y i * f y) (Y ω) - D i (fun y => y j * f y) (Y ω) =
          rot i j f (Y ω)
        rw [D_mul j _ (by fun_prop) hf.smooth,D_mul i _ (by fun_prop) hf.smooth,
          D_coord,D_coord,rot]
        simp only [eq_comm (a := j) (b := i)]
        ring

theorem coordinate_weak_scores (hy : Measurable Y) (h : CoordinateTests P Y S)
    (hu : ∀ c, MemLp (channels Y S c) 2 P) : WeakScores P Y (channels Y S) := by
  intro c
  refine ⟨hu c,fun n y => ?_⟩
  exact coordinate_identity hy h (Translated.kernel_test y (rescaling_reg n).1
    (rescaling_reg n).2.1) c

theorem coordinate_mixture {Z : Ω × Ξ → Space d} {R : Fin d → Ω × Ξ → ℝ}
    (hz : Measurable Z) (hu : ∀ c, MemLp (channels Z R c) 2 (P.prod Q))
    (ht : ∀ᵐ a ∂P, CoordinateTests Q (fun z => Z (a,z)) (fun i z => R i (a,z))) :
    WeakScores (P.prod Q) Z (channels Z R) := by
  apply mix_score_tests hz hu
  intro c n y
  filter_upwards [ht] with a ha
  have hY : Measurable (fun z => Z (a,z)) := hz.comp measurable_prodMk_left
  cases c with
  | inl i => exact coordinate_identity hY ha (Translated.kernel_test y (rescaling_reg n).1
      (rescaling_reg n).2.1) (.inl i)
  | inr p =>
    rcases p with ⟨i,j⟩
    exact coordinate_identity hY ha (Translated.kernel_test y (rescaling_reg n).1
      (rescaling_reg n).2.1) (.inr (i,j))

#print axioms coordinate_identity
#print axioms coordinate_weak_scores
#print axioms coordinate_mixture
end
end Landau.Sharp
