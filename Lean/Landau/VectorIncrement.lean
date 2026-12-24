module

public import Landau.OperatorEquation
public import Landau.GaussianStep
public import Landau.VectorGaussian

@[expose] public section

/-! The simultaneous coordinate increments have the product Gaussian law. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open WithLp
open scoped ENNReal ContDiff NNReal
open scoped RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {d : ℕ} {s t : ℝ}

variable [NeZero d]

namespace Experiment
variable (E : Experiment d)

/-- The vector of all Cartesian and edge Brownian increments on `[s,t]`. -/
def vectorStep (s t : ℝ) (w : Records d) (i : Axis d) : ℝ :=
  E.brown i t w - E.brown i s w

theorem vectorStep_measurable (s t : ℝ) : Measurable (E.vectorStep s t) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (E.brown_meas i t).sub (E.brown_meas i s)

/-- A tag whose observation time is at most `s`. -/
abbrev PastTag (s : ℝ) := {p : Tag d // p.2.1 ≤ s}

/-- The complete record history through time `s`. -/
def history (s : ℝ) (w : Records d) (p : PastTag (d := d) s) : ℝ := E.obs w p.1

theorem vectorStep_law (hs : 0 ≤ s) (hst : s ≤ t) :
    E.P.map (E.vectorStep s t) = Measure.pi (fun _ : Axis d =>
      gaussianReal 0 (t-s).toNNReal) := by
  let ν := E.P.map (E.vectorStep s t)
  have hchar : ∀ u : PiLp 2 (fun _ : Axis d => ℝ),
      charFun (ν.map (toLp 2)) u =
        ∏ i, charFun (gaussianReal 0 (t-s).toNNReal) (u i) := by
    intro u
    rw [charFun_map_eq_charFun_map_inner_one
      (WithLp.measurable_toLp 2 (Axis d → ℝ)).aemeasurable u]
    have hmap : ν.map (fun x : Axis d → ℝ => inner ℝ (toLp 2 x) u) =
        E.P.map (phaseIncrement (fun i => u i) E.brown s t) := by
      calc
        ν.map (fun x : Axis d → ℝ => inner ℝ (toLp 2 x) u) =
            E.P.map (fun w => inner ℝ (toLp 2 (E.vectorStep s t w)) u) := by
          rw [show ν = E.P.map (E.vectorStep s t) from rfl]
          rw [Measure.map_map (by fun_prop) (E.vectorStep_measurable s t)]
          rfl
        _ = E.P.map (phaseIncrement (fun i => u i) E.brown s t) := by
          apply congrArg (fun f : Records d → ℝ => E.P.map f)
          funext w
          simp [PiLp.inner_apply, phaseIncrement, vectorStep, brown]
    rw [hmap]
    rw [E.phase_char (fun i => u i) hs hst 1]
    simp only [one_pow, one_mul]
    rw [← charFun_gaussian_product (ι := Axis d) (v := t-s)
      (sub_nonneg.mpr hst) (fun i : Axis d => u i)]
  have hν : IsFiniteMeasure ν := by infer_instance
  exact @measure_eq_pi_of_charFun (Axis d) (inferInstance)
    (fun _ : Axis d => gaussianReal 0 (t-s).toNNReal) ν (fun _ => inferInstance) hν hchar

end Experiment

end
end Landau.Velocity.Walk
