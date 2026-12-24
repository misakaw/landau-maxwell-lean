module

public import Landau.SampleSeed
public import Landau.WalkCoupling

@[expose] public section

/-! Realize the deterministic transition measures as laws on one sample space.
The drivers have variance rate 1 / count, matching the normalization of each
noise vector in the symmetric walk. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


section
variable {E : Type*}

noncomputable def iterateSeed (T : ℕ → Event d → E → E) (x : E) : ℕ → Seed d → E
  | 0, _ => x
  | j+1, w => T j (w j) (iterateSeed T x j w)

theorem iterate_past (T : ℕ → Event d → E → E) (x : E) (k : ℕ) :
    Past k (iterateSeed T x k) := by
  induction k with
  | zero => exact fun _ _ _ => rfl
  | succ k ih =>
    intro w v hw
    rw [iterateSeed,iterateSeed,hw k (by omega),ih w v (fun i hi => hw i (by omega))]

theorem iterate_law [NeZero d] [MeasurableSpace E] {T : ℕ → Event d → E → E}
    (hT : ∀ j u, Measurable (T j u)) (x : E) (k : ℕ) :
    (toss d).map (iterateSeed T x k) = run T (Measure.dirac x) k := by
  induction k with
  | zero =>
    change (toss d).map (fun _ => x) = Measure.dirac x
    rw [Measure.map_const,measure_univ,one_smul]
  | succ k ih =>
    rw [run,← ih]
    exact (iterate_past T x k).map_update (hT k)

end

abbrev System.sample (S : System d) (δ : ℝ) (x : Space d) := iterateSeed (S.step δ) x

theorem System.sample_law [NeZero d] (S : System d) (δ : ℝ) (x : Space d) (k : ℕ) :
    (toss d).map (S.sample δ x k) = S.law (Measure.dirac x) δ k :=
  iterate_law (S.step_meas _) _ _

theorem sample_coupling [NeZero d] (S U : System d) (δ : ℝ) (k : ℕ) :
    (toss d).map (fun w => (S.sample δ 0 k w,U.sample δ 0 k w)) = coupling S U δ k := by
  have he (k : ℕ) (w : Seed d) : (S.sample δ 0 k w,U.sample δ 0 k w) =
      iterateSeed (coupled S U δ) 0 k w := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [System.sample,iterateSeed,← ih,coupled]
  rw [funext (he k)]
  exact iterate_law (coupled_meas _ _ _) _ _

def kick (δ : ℝ) (a : Channel d) (u : Event d) :=
  if a = u.1 then (if u.2 then Real.sqrt δ else -Real.sqrt δ) else 0

def signal (δ : ℝ) (a : Channel d) (k : ℕ) (w : Seed d) :=
  ∑ j ∈ Finset.range k, kick δ a (w j)

theorem signal_past (δ : ℝ) (a : Channel d) (k : ℕ) : Past k (signal δ a k) := by
  intro w v h
  exact Finset.sum_congr rfl fun i hi => congrArg _ (h i (Finset.mem_range.mp hi))

@[simp] theorem signal_zero (δ : ℝ) (a : Channel d) (w : Seed d) : signal δ a 0 w = 0 := by
  simp [signal]

theorem signal_succ (δ : ℝ) (a : Channel d) (k : ℕ) (w : Seed d) :
    signal δ a (k+1) w = signal δ a k w + kick δ a (w k) := Finset.sum_range_succ _ k

theorem kick_sum (δ : ℝ) (u : Event d) (F : Channel d → Space d) :
    (∑ a, kick δ a u • F a) = (if u.2 then Real.sqrt δ else -Real.sqrt δ) • F u.1 := by
  simp [kick,ite_smul]

theorem sample_move (S : System d) (δ : ℝ) (x : Space d) (k : ℕ) (w : Seed d) :
    S.sample δ x (k+1) w = move δ (S.sample δ x k w) (S.drift (S.sample δ x k w))
      (S.noise (w k).1 (k*δ) (S.sample δ x k w)) (w k).2 := rfl

end
end Landau.Velocity.Walk
