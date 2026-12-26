module
public import Sharp.PinEnergy
public import Sharp.BrownianPin

@[expose] public section
namespace Landau.Sharp
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def unitTimes : Set ℝ≥0 := Set.Icc 0 1

def pinPath {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  pinned B t.toNNReal ω

def sampleEnergy (z w : ℝ) (p : ↥unitTimes → ℝ) : ℝ :=
  limsup (fun n =>
    ∑ t ∈ timeNodes n, timeWeight n t *
      (z + t * w + Real.sqrt 2 * p ⟨min t.toNNReal 1, by
        simp [unitTimes]⟩) ^ 2) atTop

theorem sampleEnergy_measurable (z : ℝ) :
    Measurable (fun u : ℝ × (↥unitTimes → ℝ) => sampleEnergy z u.1 u.2) := by
  unfold sampleEnergy
  apply Measurable.limsup
  intro n
  classical
  apply Finset.measurable_sum
  intro t ht
  fun_prop

theorem sampleEnergy_eq {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h : Continuous (fun t => B t ω)) (z w : ℝ) :
    sampleEnergy z w (fun t => pinned B t.1 ω) = pinEnergy (pinPath B) z w ω := by
  let f : ℝ → ℝ := fun t => (z + t * w + Real.sqrt 2 * pinPath B t ω) ^ 2
  have hb : Continuous (fun t : ℝ => B t.toNNReal ω) := h.comp continuous_real_toNNReal
  have hf : Continuous f := by
    dsimp [f, pinPath, pinned]
    fun_prop
  have hseq : ∀ n, (∑ t ∈ timeNodes n, timeWeight n t *
      (z + t * w + Real.sqrt 2 * pinned B
        ⟨min t.toNNReal 1, by simp⟩ ω) ^ 2) =
      ∑ t ∈ timeNodes n, timeWeight n t * f t := by
    intro n
    apply Finset.sum_congr rfl
    intro t ht
    have htI := timeNode_mem ht
    have htNN : t.toNNReal ≤ 1 := Real.toNNReal_le_one.mpr htI.2
    change timeWeight n t * (z + t * w + Real.sqrt 2 *
      pinned B (min t.toNNReal 1) ω) ^ 2 =
      timeWeight n t * (z + t * w + Real.sqrt 2 * pinned B t.toNNReal ω) ^ 2
    rw [min_eq_left htNN]
  have hlim := (time_limit f hf).congr' (Filter.Eventually.of_forall fun n => (hseq n).symm)
  calc
    sampleEnergy z w (fun t => pinned B t.1 ω) = ∫ t in (0 : ℝ)..1, f t := by
      unfold sampleEnergy
      exact hlim.limsup_eq
    _ = pinEnergy (pinPath B) z w ω := by
      simp [pinEnergy, shiftedPin, pinPath, f]
