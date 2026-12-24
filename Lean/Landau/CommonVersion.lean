module

public import Landau.ExistExperiment
public import Landau.PathObservation

@[expose] public section

/-! Assemble continuous versions on a single space. Agreement is
coordinatewise almost sure. A common exceptional set over uncountably
many coordinates is neither assumed nor needed for cylinder tests. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable [NeZero d]

namespace Experiment
variable (E : Experiment d)

def scalar (M : Model d) (i : Fin d) (t : ℝ) (w : Records d) := E.path M t w i

theorem scalar_meas (M : Model d) (i : Fin d) (t : ℝ) : Measurable (E.scalar M i t) :=
  (measurable_pi_apply i).comp (E.path_meas M t)

theorem scalar_bound (M : Model d) (i : Fin d) (N : ℕ) :
    ∃ C : ℝ, ∀ s ∈ Icc (0:ℝ) N, ∀ t ∈ Icc s N,
      Integrable (fun w => (E.scalar M i t w - E.scalar M i s w)^4) E.P ∧
      (∫ w, (E.scalar M i t w - E.scalar M i s w)^4 ∂E.P) ≤ C * (t-s)^2 := by
  obtain ⟨C,hg⟩ := M.control N (Nat.cast_nonneg _)
  exact ⟨_,fun _ hs _ ht => E.increment M hg hs.1 ht.1 ht.2 i⟩

theorem replace_obs {Y : Records d → Records d}
    (hm : Measurable Y) (he : ∀ p, ∀ᵐ w ∂E.P, Y w p = E.obs w p)
    (hc : ∀ (M : Model d) (i : Fin d) (w : Records d),
      ContinuousOn (fun t => Y w (M,t,i)) (Ici (0:ℝ))) :
    ∃ E' : Experiment d, E'.ContinuousPaths := by
  have hh : ∀ {F : Records d → ℝ}, Cylinder F → ∀ {C : ℝ}, (∀ r, ‖F r‖ ≤ C) →
      Tendsto (fun n => ∫ w, F (record n w) ∂toss d) refineNat
        (𝓝 (∫ w, F (Y w) ∂E.P)) := by
    intro F hf C hb
    obtain ⟨s,hs⟩ := hf.finite
    have hv : ∀ᵐ w ∂E.P, ∀ i : s, Y w i.1 = E.obs w i.1 := ae_all_iff.mpr fun i => he _
    have ha : (fun w => F (Y w)) =ᵐ[E.P] fun w => F (E.obs w) :=
      hv.mono fun w hw => hs _ _ fun i hi => hw ⟨i,hi⟩
    rw [integral_congr_ae ha]
    exact E.convergence hf hb
  exact ⟨⟨E.P,E.prob,Y,hm,hh⟩,fun M w => continuousOn_pi.mpr fun i => hc M i w⟩

theorem continuous_of_versions
    (hv : ∀ (M : Model d) (i : Fin d), ∃ Y : ℝ → Records d → ℝ,
      (∀ t, Measurable (Y t)) ∧ (∀ t, 0 ≤ t → Y t =ᵐ[E.P] E.scalar M i t) ∧
      ∀ w, ContinuousOn (fun t => Y t w) (Ici 0)) :
    ∃ E' : Experiment d, E'.ContinuousPaths := by
  choose V hm he hc using hv
  let Y (w : Records d) (p : Tag d) :=
    if 0 ≤ p.2.1 then V p.1 p.2.2 p.2.1 w else E.obs w p
  apply E.replace_obs (Y := Y)
  · apply Measurable.of_eval
    rintro ⟨M,t,i⟩
    by_cases ht : 0 ≤ t
    · simp only [Y,ht,ite_true]
      exact hm M i t
    simp only [Y,ht,ite_false]
    exact (measurable_pi_apply _).comp E.meas
  · rintro ⟨M,t,i⟩
    by_cases ht : 0 ≤ t
    · simp only [Y,ht,ite_true]
      exact he M i t ht
    exact ae_of_all _ fun w => by simp [Y,ht]
  · intro M i w
    exact (hc M i w).congr (fun t ht => by simp [Y,show 0 ≤ t from ht])

end Experiment

end
end Landau.Velocity.Walk
