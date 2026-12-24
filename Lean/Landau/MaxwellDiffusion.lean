module

public import Landau.TaggedScaling

@[expose] public section

/-! A random initial point independent of the entire family of drivers.
The physical law is the nonlinear weak solution at every nonnegative
time. The final identity is written without dividing by the atom mass. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable [NeZero d] {μ : Measure (Space d)}

namespace Experiment
variable (E : Experiment d)

def velocity (μ : Measure (Space d)) := E.flow (physical_affine μ)

def pathLaw (μ : Measure (Space d)) (t : ℝ) :=
  (E.P.prod μ).map (E.velocity μ t)

theorem prob_start (μ : Measure (Space d)) [IsProbabilityMeasure μ] :
    (E.P.prod μ).map Prod.snd = μ := measurePreserving_snd.map_eq

theorem driver_independence (μ : Measure (Space d)) [IsProbabilityMeasure μ] :
    IndepFun (fun p : World d => fun i t => E.drivers i t p) Prod.snd (E.P.prod μ) :=
  indepFun_prod (X := fun w => fun i t => E.brown i t w) (Y := id)
    (Measurable.of_eval fun i => Measurable.of_eval fun t => E.brown_meas i t)
    measurable_id

variable [IsProbabilityMeasure μ]

theorem velocity_sde (hc : E.ContinuousPaths) (hμ : SecondMoments μ) :
    IntegralEquation (E.P.prod μ) (fun x => (-2:ℝ) • x) (physicalK μ) E.drivers
      (E.velocity μ) Prod.snd :=
  E.flow_sde (physical_affine μ) hc (physical_rep μ) hμ

theorem velocity_law (hμ : SecondMoments μ) (ht : 0 ≤ t) :
    E.pathLaw μ t = evolution μ 1 t := E.flow_law (physical_affine μ) hμ ht

theorem velocity_solution (hs : Standard μ) (hd : 2 ≤ d) :
    MomentFlow (E.pathLaw μ) ∧ E.pathLaw μ 0 = μ := by
  have h₀ : E.pathLaw μ 0 = μ := by
    rw [E.velocity_law hs.toSecondMoments le_rfl,evolution_zero]
  refine ⟨LinearMoments.momentFlow ?_ (h₀.symm ▸ hs),h₀⟩
  rw [h₀]
  have h := linear_solution hs hd zero_lt_one
  have he (t : ℝ) (ht : 0 ≤ t) := E.velocity_law hs.toSecondMoments ht
  refine ⟨hd,?_,?_,?_,?_,?_⟩
  · intro t ht
    rw [he t ht]; exact h.prob t ht
  · intro t ht
    rw [he t ht]; exact h.second t ht
  · intro b hb
    obtain ⟨C,hc⟩ := h.bounded b hb
    exact ⟨C,fun t ht => by rw [he t ht.1]; exact hc t ht⟩
  · intro φ hf hc
    exact (h.cont _ hf hc).congr fun t ht => by rw [he t ht]
  · intro φ hf hc
    exact (h.equation _ hf hc).congr_on (fun t ht => by rw [he t ht])
      (fun t ht => by rw [he t ht])

end Experiment

end
end Landau.Velocity.Walk

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

variable {ι : Type*} [Fintype ι]


namespace Cloud

theorem point_mass (A : Cloud ι d) (i : ι) :
    A.start {A.z i} = ENNReal.ofReal (A.p i) := by
  rw [start,A.apply_combination _ (measurableSet_singleton _),Finset.sum_eq_single i]
  · rw [Measure.dirac_apply_of_mem (mem_singleton _),mul_one]
  · intro j _ hji
    rw [Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (fun h => hji (A.distinct (mem_singleton_iff.mp h))),mul_zero]
  · simp

variable [NeZero d] {A : Cloud ι d}

theorem start_restrict (E : Experiment d) (A : Cloud ι d) (i : ι) :
    (E.P.prod A.start).restrict {p : World d | p.2 = A.z i} =
      ENNReal.ofReal (A.p i) • E.P.map (fun w => (w,A.z i)) := by
  have he : {p : World d | p.2 = A.z i} =
      (univ : Set (Records d)) ×ˢ ({A.z i} : Set (Space d)) := by ext; simp
  rw [he,← Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_singleton,A.point_mass,
    Measure.prod_smul_right,Measure.prod_dirac]

theorem conditional_scaling (E : Experiment d) (hs : Standard A.start)
    (hd : 2 ≤ d) (hh : 0 < h) (ht : 0 ≤ t) (i : ι) :
    ((E.P.prod A.start).restrict {p : World d | p.2 = A.z i}).map
        (fun p => toAtom A.start (A.z i) h (E.velocity A.start (h*t) p)) =
      ENNReal.ofReal (A.p i) • E.P.map (E.path (localModel A.start (A.z i) h) t) := by
  have hm : Measurable (fun p => toAtom A.start (A.z i) h (E.velocity A.start (h*t) p)) :=
    (toAtom_cont _ _ _).measurable.comp (E.flow_meas _ _)
  rw [start_restrict,Measure.map_smul _ hm.aemeasurable,Measure.map_map hm measurable_prodMk_right,
    ← tagged_scaled E hs hd hh ht i]
  rfl

theorem conditional_law (E : Experiment d) (hs : Standard A.start)
    (hd : 2 ≤ d) (hh : 0 < h) (i : ι) :
    ((E.P.prod A.start).restrict {p : World d | p.2 = A.z i}).map
        (fun p => toAtom A.start (A.z i) h (E.velocity A.start h p)) =
      ENNReal.ofReal (A.p i) • localLaw A.start (A.z i) h := by
  simpa only [mul_one,local_law] using conditional_scaling E hs hd hh zero_le_one i

end Cloud


end
end Landau.Velocity.Atom
