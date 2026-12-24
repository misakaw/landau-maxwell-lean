module

public import Landau.Cylinders

@[expose] public section

/-! Joint realizations of all finite-dimensional limits. Bounds pass by
truncation, even for polynomial observations of several times. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable [NeZero d]

structure Experiment (d : ℕ) [NeZero d] where
  P : Measure (Records d)
  prob : IsProbabilityMeasure P
  obs : Records d → Records d
  meas : Measurable obs
  convergence : ∀ {F : Records d → ℝ}, Cylinder F → ∀ {C : ℝ}, (∀ r, ‖F r‖ ≤ C) →
    Tendsto (fun n => ∫ w, F (record n w) ∂toss d) refineNat (𝓝 (∫ w, F (obs w) ∂P))

attribute [instance] Experiment.prob

namespace Experiment
variable (E : Experiment d)

def path (M : Model d) (t : ℝ) (w : Records d) := M.value t (E.obs w)
def noise (a : Channel d) (t : ℝ) (w : Records d) := driver a t (E.obs w)

theorem path_meas (M : Model d) (t : ℝ) : Measurable (E.path M t) :=
  (M.cylinder t).measurable.comp E.meas

theorem noise_meas (a : Channel d) (t : ℝ) : Measurable (E.noise a t) :=
  (driver_cylinder a t).measurable.comp E.meas

theorem of_marginals (P : Measure (Records d)) [IsProbabilityMeasure P]
    (h : ∀ s : Finset (Tag d), ∀ F : (s → ℝ) → ℝ, Continuous F →
      (∃ C : ℝ, ∀ r, ‖F r‖ ≤ C) →
      Tendsto (fun n => ∫ w, F (s.restrict (record n w)) ∂toss d) refineNat
        (𝓝 (∫ r, F (s.restrict r) ∂P))) : Nonempty (Experiment d) := by
  classical
  refine ⟨P,inferInstance,id,measurable_id,?_⟩
  intro f hf C hb
  obtain ⟨s,F,hF,rfl⟩ := hf.factor
  apply h s F hF
  refine ⟨C,fun y => ?_⟩
  let x := fun i => if hi : i ∈ s then y ⟨i,hi⟩ else 0
  have he : s.restrict x = y := by
    ext i
    simp [x,Finset.restrict,i.property]
  rw [← he]
  exact hb x

theorem bound {F : Records d → ℝ} {B : ℕ → ℝ} {C : ℝ}
    (hf : Cylinder F) (hn : ∀ r, 0 ≤ F r) (ht : Tendsto B refineNat (𝓝 C))
    (hb : ∀ᶠ n in refineNat, Integrable (fun w => F (record n w)) (toss d) ∧
      (∫ w, F (record n w) ∂toss d) ≤ B n) :
    Integrable (fun w => F (E.obs w)) E.P ∧ (∫ w, F (E.obs w) ∂E.P) ≤ C := by
  let G (k : ℕ) (r : Records d) := min (F r) k
  have hg (k : ℕ) : Cylinder (G k) :=
    hf.comp (T := fun x => min x (k:ℝ)) (continuous_id.min continuous_const)
  have hn' (k : ℕ) (r : Records d) : 0 ≤ G k r := le_min (hn r) (Nat.cast_nonneg _)
  have hu (k : ℕ) (r : Records d) : ‖G k r‖ ≤ k := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hn' _ _)]
    exact min_le_right _ _
  have hi (k : ℕ) : Integrable (fun w => G k (E.obs w)) E.P :=
    Integrable.of_bound (((hg k).measurable.comp E.meas).aestronglyMeasurable) k
      (ae_of_all _ fun _ => hu _ _)
  have hm (n : ℕ) : Measurable (record (d := d) n) := by
    refine Measurable.of_eval fun p => ?_
    exact ((p.1.past n p.2.1).comp (fun v => v p.2.2)).meas
  have hi' (k n : ℕ) : Integrable (fun w => G k (record n w)) (toss d) :=
    Integrable.of_bound (((hg k).measurable.comp (hm n)).aestronglyMeasurable) k
      (ae_of_all _ fun _ => hu _ _)
  have hc (k : ℕ) : (∫ w, G k (E.obs w) ∂E.P) ≤ C := by
    refine le_of_tendsto_of_tendsto (E.convergence (hg k) (hu k)) ht ?_
    filter_upwards [hb] with n hh
    exact (integral_mono (hi' k n) hh.1 (fun _ => min_le_left _ _)).trans hh.2
  have hl (w : Records d) : Tendsto (fun k => G k (E.obs w)) atTop (𝓝 (F (E.obs w))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (F (E.obs w)))]
      with k hk
    exact (min_eq_left hk).symm
  have hh := integrable_fatou (G := fun k w => G k (E.obs w)) hi
    (fun k w => hn' k _) hc hl (hf.measurable.comp E.meas).aestronglyMeasurable
  have hlim : Tendsto (fun k => ∫ w, G k (E.obs w) ∂E.P) atTop (𝓝 (∫ w, F (E.obs w) ∂E.P)) :=
    tendsto_integral_of_dominated_convergence (fun w => F (E.obs w))
    (fun k => (hi k).aestronglyMeasurable) hh (fun k => ae_of_all _ fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hn' _ _)]
      exact min_le_left _ _) (ae_of_all _ hl)
  exact ⟨hh,le_of_tendsto hlim (Eventually.of_forall hc)⟩

theorem bound_const {F : Records d → ℝ} {C : ℝ}
    (hf : Cylinder F) (hn : ∀ r, 0 ≤ F r)
    (hb : ∀ᶠ n in refineNat, Integrable (fun w => F (record n w)) (toss d) ∧
      (∫ w, F (record n w) ∂toss d) ≤ C) :
    Integrable (fun w => F (E.obs w)) E.P ∧ (∫ w, F (E.obs w) ∂E.P) ≤ C :=
  E.bound hf hn tendsto_const_nhds hb

end Experiment

end
end Landau.Velocity.Walk
