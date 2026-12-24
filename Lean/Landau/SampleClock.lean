module

public import Landau.PathObservation

@[expose] public section

/-! Keep the rounded observation time as an extra deterministic process.
This allows simultaneous convergence of drift sums on arbitrary partitions,
even when their points are not aligned with the fine mesh. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}

variable [NeZero d]

def timeSystem (d : ℕ) [NeZero d] : System d where
  drift _ := e 0
  noise _ _ _ := 0
  drift_smooth := contDiff_const
  noise_smooth _ _ := contDiff_const
  joint _ := continuous_const

def timeModel (d : ℕ) [NeZero d] : Model d where
  sys := timeSystem d
  control := by
    intro T _
    refine ⟨1,zero_le_one,fun x => ?_,fun _ _ _ x => ?_⟩
    · change r2 (e (0 : Fin d)) ≤ 1 * weight x
      rw [basis_r2,one_mul]
      exact weight_ge x
    · simpa [timeSystem,r2] using (weight_pos x).le
  start := 0

def elapsed (t : ℝ) (r : Records d) := (timeModel d).value t r 0

theorem elapsed_cylinder (t : ℝ) : Cylinder (elapsed (d:=d) t) :=
  Cylinder.coord (timeModel d,t,0)

theorem time_sample (δ : ℝ) (k : ℕ) (w : Seed d) :
    (timeSystem d).sample δ 0 k w 0 = k*δ := by
  induction k with
  | zero => simp [System.sample,iterateSeed]
  | succ k ih =>
    rw [sample_move]
    change move δ _ (e 0) 0 (w k).2 0 = _
    simp [move,e,ih,add_mul]

theorem elapsed_read (t : ℝ) (n : ℕ) (w : Seed d) :
    elapsed t (record n w) = tick n t * mesh 1 n := time_sample _ _ w

theorem Experiment.elapsed_ae (E : Experiment d) (ht : 0 ≤ t) :
    ∀ᵐ w ∂E.P, elapsed t (E.obs w) = t := by
  have hf : Cylinder (fun r : Records d => (elapsed t r - t)^2) :=
    (elapsed_cylinder t).comp (T := fun x => (x-t)^2) (by fun_prop)
  have hl := ((grid_limit zero_lt_one ht).sub_const t).pow 2
  rw [sub_self,zero_pow (by decide : 2 ≠ 0)] at hl
  have hh := E.bound hf (fun _ => sq_nonneg _) hl (by
    apply Eventually.of_forall
    intro n
    simp only [elapsed_read,tick]
    exact ⟨integrable_const _,by simp⟩)
  have he := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hh.1).mp
    (le_antisymm hh.2 (integral_nonneg fun _ => sq_nonneg _))
  filter_upwards [he] with w hw
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hw)

end
end Landau.Velocity.Walk
