module

public import Landau.Motion

@[expose] public section

/-! A single step of the Picard construction is a measurable function
of the records. The same function can be applied to either noise path. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


open scoped NNReal

variable {Ω : Type} {μ : Measure (Space d)} {z : Space d} {π : ℕ → ℝ} {N : ℕ} {r : ℝ}
  {B : Axis d → ℝ → Ω → ℝ} {U V : ℕ → Ω → Space d}

def sketch (μ : Measure (Space d)) (z : Space d) (π : ℕ → ℝ) (N : ℕ)
    (B : Axis d → ℝ → Ω → ℝ) (U : ℕ → Ω → Space d) (w : Ω) :=
  z + ∑ i ∈ Finset.range N, ((π (i+1)-π i) • drag (U i w) +
    ∑ a, (B a (π (i+1)) w - B a (π i) w) • physicalK μ a (π i) (U i w))

theorem sketch_sub (μ : Measure (Space d)) (z : Space d) (π : ℕ → ℝ) (N : ℕ)
    (B : Axis d → ℝ → Ω → ℝ) (U V : ℕ → Ω → Space d) (w : Ω) :
    sketch μ z π N B U w - sketch μ z π N B V w =
      (∑ i ∈ Finset.range N, (π (i+1)-π i) • (drag (U i w)-drag (V i w))) +
      ∑ i ∈ Finset.range N, ∑ a, (B a (π (i+1)) w - B a (π i) w) •
        (physicalK μ a (π i) (U i w) - physicalK μ a (π i) (V i w)) := by
  simp only [sketch,smul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  abel

abbrev Rule (d : ℕ) := NoisePaths d → Space d

def predict (μ : Measure (Space d)) (z : Space d) (π : ℕ → ℝ) (N : ℕ)
    (u : ℕ → Rule d) : Rule d :=
  sketch μ z π N (fun i t p => p i t.toNNReal) u

theorem Partition.predict_apply (hp : Partition π N t r)
    (μ : Measure (Space d)) (z : Space d) (u : ℕ → Rule d)
    (B : Axis d → ℝ → Ω → ℝ) :
    predict μ z π N u ∘ traceNoise B =
      sketch μ z π N B (fun i => u i ∘ traceNoise B) := by
  funext w
  have hπ (i) : 0 ≤ π i := hp.start ▸ hp.mono (Nat.zero_le i)
  simp only [predict,sketch,Function.comp_apply,traceNoise,Real.coe_toNNReal _ (hπ _)]

variable [NeZero d]

theorem sketch_meas [m₀ : MeasurableSpace Ω] (μ : Measure (Space d)) (z : Space d)
    (hb : ∀ a, ∀ i ≤ N, Measurable (B a (π i))) (hu : ∀ i < N, Measurable (U i)) :
    Measurable (sketch μ z π N B U) := by
  have hd : Continuous (drag (d := d)) := by unfold drag; fun_prop
  unfold sketch
  refine measurable_const.add (Finset.measurable_sum (Finset.range N) fun i hi => ?_)
  have hx := Finset.mem_range.mp hi
  refine ((measurable_const (a := π (i+1)-π i)).smul (hd.measurable.comp (hu i hx))).add
    (Finset.measurable_sum _ fun a _ => ?_)
  exact ((hb a (i+1) hx).sub (hb a i hx.le)).smul
    (((physical_rep μ).cont a (π i)).measurable.comp (hu i hx))

theorem predict_meas (μ : Measure (Space d)) (z : Space d) {u : ℕ → Rule d}
    (hu : ∀ i < N, Measurable (u i)) : Measurable (predict μ z π N u) :=
  sketch_meas _ _ (fun a _ _ => (measurable_pi_apply _).comp (measurable_pi_apply a)) hu

variable [m : MeasurableSpace Ω] {P : Measure Ω}

theorem Motion.predict_adapted (X : Motion P μ z) (hp : Partition π N t r)
    {u : ℕ → Rule d} (hu : ∀ i < N, Measurable[X.info (π i)] (u i ∘ traceNoise X.noise)) :
    Measurable[X.info t] (predict μ z π N u ∘ traceNoise X.noise) := by
  rw [hp.predict_apply]
  refine sketch_meas (m₀ := X.info t) μ z ?_ ?_
  · exact fun a i hi => (X.standard.adapted a _).mono (X.info.mono (hp.inside hi).2) le_rfl
  exact fun i hi => (hu i hi).mono (X.info.mono (hp.inside hi.le).2) le_rfl

end
end Landau.Velocity.Walk
