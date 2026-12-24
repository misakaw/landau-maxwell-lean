module

public import SemanticAudit.Literal
public import SemanticAudit.KernelFlux

@[expose] public section

/-! The ordinary and cutoff forms of the original Landau flux. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Landau.Velocity

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

namespace FluxCheck

def averageTerm (h : V d → ℝ) (i : Fin d) (v w : V d) : ℝ :=
  (∑ j, derivAt j h v * (a (v-w) i j * h w)) + h v * ((v i - w i) * h w)

theorem average_integral (hA : Coefficients h) (i : Fin d) (v : V d) :
    Mean volume (flux h i v) (averageTerm h i v) := by
  have hm (j : Fin d) : Mean volume (adiff h i j v) (fun w => a (v-w) i j * h w) :=
    ⟨hA.matInt i j v,rfl⟩
  have hn : Mean volume (adrift h i v) (fun w => (v i - w i) * h w) :=
    ⟨hA.vecInt i v,rfl⟩
  have he (j : Fin d) : Mean volume (adiff h i j v * derivAt j h v)
      (fun w => derivAt j h v * (a (v-w) i j * h w)) := by
    rw [mul_comm]
    exact (hm j).scale _
  unfold flux averageTerm
  rw [mul_comm (adrift h i v)]
  exact (Mean.sum (s := Finset.univ) fun j _ => he j).add (hn.scale (h v))

theorem flip_C1 (v : V d) (i j : Fin d) :
    ContDiff ℝ 1 (fun w : V d => a (v-w) i j) :=
  ((entry_smooth i j).of_le (by simp)).comp (contDiff_const.sub contDiff_id)

theorem pair_formula (hs : ContDiff ℝ 1 h) (v w : V d) (j : Fin d) :
    derivAt j (fun x => h x * h w) v - derivAt j (fun y => h v * h y) w =
      derivAt j h v * h w - h v * derivAt j h w := by
  change derivAt j (h * (fun _ => h w)) v - derivAt j ((fun _ => h v) * h) w = _
  rw [Spatial.d_mul hs contDiff_const, Spatial.d_mul contDiff_const hs]
  simp [derivAt,mul_comm]

theorem current_difference (hd : 2 ≤ d) (hs : ContDiff ℝ 1 h) (v w : V d) (i : Fin d) :
    currentTerm h i v w - averageTerm h i v w =
      -h v * ∑ j, derivAt j ((fun y => a (v-y) i j) * h) w := by
  have hrow (j : Fin d) :
      a (v-w) i j * (derivAt j h v * h w - h v * derivAt j h w) =
      derivAt j h v * (a (v-w) i j * h w) +
      (-h v * derivAt j ((fun y => a (v-y) i j) * h) w +
       (h v * h w) * derivAt j (fun y => a (v-y) i j) w) := by
    rw [Spatial.d_mul (flip_C1 v i j) hs]
    ring
  simp only [currentTerm, pair_formula hs, hrow, Finset.sum_add_distrib, ← Finset.mul_sum,
    div_kernel hd, averageTerm]
  ring

theorem vanishes_difference (hd : 2 ≤ d) (hA : Coefficients h) (hs : ContDiff ℝ 1 h)
    (v : V d) (i : Fin d) :
    Vanishes (fun w => currentTerm h i v w - averageTerm h i v w) := by
  have hj (j : Fin d) :
      Vanishes (derivAt j ((fun y => a (v-y) i j) * h)) :=
    vanishes_C1 ((flip_C1 v i j).mul hs) (hA.matInt i j v) j
  exact ((Vanishes.sum (s := Finset.univ) fun j _ => hj j).const_mul (-h v)).congr
    fun w => (current_difference hd hs v w i).symm

/-- Even when global derivative integrability is unavailable, the original
two-velocity current converges to the averaged divergence flux under a cutoff. -/
theorem current_limit (hd : 2 ≤ d) (hA : Coefficients h) (hs : ContDiff ℝ 1 h)
    (v : V d) (i : Fin d) :
    (∀ n, Integrable (fun w => cut n w * currentTerm h i v w)) ∧
    Tendsto (fun n => ∫ w, cut n w * currentTerm h i v w) atTop (𝓝 (flux h i v)) := by
  have hh := vanishes_difference hd hA hs v i
  have ha := average_integral hA i v
  have hz := hh.tend.add (truncated_tendsto ha.integrable)
  rw [zero_add,ha.value] at hz
  have he (n : ℕ) :
      (fun w => cut n w * currentTerm h i v w) =
      (fun w => cut n w * (currentTerm h i v w - averageTerm h i v w)) +
        (fun w => cut n w * averageTerm h i v w) := by
    ext w
    simp only [Pi.add_apply]
    ring
  constructor
  · intro n
    rw [he]
    exact (cut_integrable _ hh.cont).add (cut_times_integrable _ ha.integrable)
  · refine hz.congr' (Eventually.of_forall fun n => ?_)
    unfold truncated
    dsimp only
    rw [he n]
    exact (integral_add (cut_integrable _ hh.cont) (cut_times_integrable _ ha.integrable)).symm

theorem raw_eq_average (hd : 2 ≤ d) (hA : Coefficients h) (hs : ContDiff ℝ 1 h)
    (i : Fin d) (v : V d) (hi : Integrable (currentTerm h i v)) :
    current h i v = flux h i v :=
  tendsto_nhds_unique (truncated_tendsto hi) (current_limit hd hA hs v i).2

end FluxCheck

end
end Article
