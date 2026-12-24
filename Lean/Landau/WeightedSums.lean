module

public import Landau.SquareBound

@[expose] public section

/-! Two deterministic inequalities for the mean-square iteration.
A left exponential sum is bounded by a telescoping difference. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {π : ℕ → ℝ} {N : ℕ} {r T a c : ℝ}

theorem Partition.weighted (hp : Partition π N t r) (ht : t ≤ T) (u : ℕ → Space d) :
    r2 (∑ i ∈ Finset.range N, (π (i+1)-π i) • u i) ≤
      (1+T)^2 * ∑ i ∈ Finset.range N, (π (i+1)-π i) * r2 (u i) := by
  let z := ∑ i ∈ Finset.range N, (π (i+1)-π i) • u i
  have hh (i : ℕ) :
      2*(1+T)*testVec z ((π (i+1)-π i) • u i) ≤
      (π (i+1)-π i)*r2 z + (1+T)^2*((π (i+1)-π i)*r2 (u i)) := by
    rw [map_smul,smul_eq_mul]
    have hi := mul_le_mul_of_nonneg_left (testVec_bound z (u i) (1+T))
      (sub_nonneg.mpr (hp.mono i.le_succ))
    linarith only [hi]
  have h := Finset.sum_le_sum (s := Finset.range N) fun i _ => hh i
  rw [← Finset.mul_sum,← map_sum,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    Finset.sum_range_sub,hp.endpt,hp.start,sub_zero] at h
  have ht0 : 0 ≤ t := hp.start ▸ hp.endpt ▸ hp.mono (Nat.zero_le _)
  change 2*(1+T)*testVec z z ≤ _ at h
  rw [testVec_self] at h
  change r2 z ≤ _
  linarith only [h,r2_nonneg z,mul_nonneg (show 0 ≤ 2*T-t by linarith) (r2_nonneg z)]

theorem Partition.weighted_square [IsProbabilityMeasure P] (hp : Partition π N t r)
    (ht : t ≤ T) {Y : ℕ → Ω → Space d} {A : ℕ → ℝ}
    (hy : ∀ i < N, SquareBound P (Y i) (A i)) :
    SquareBound P (fun w => ∑ i ∈ Finset.range N, (π (i+1)-π i) • Y i w)
      ((1+T)^2 * ∑ i ∈ Finset.range N, (π (i+1)-π i)*A i) := by
  have hu := Square.finSum (P := P) (Finset.range N) (Y := fun i w => (π (i+1)-π i) • Y i w)
    fun i hi => (hy i (Finset.mem_range.mp hi)).square.smul _
  have hv (i) (hi : i ∈ Finset.range N) :
      Integrable (fun w => (π (i+1)-π i)*r2 (Y i w)) P :=
    (hy i (Finset.mem_range.mp hi)).square.int.const_mul _
  have h := (integrable_finsetSum _ hv).const_mul ((1+T)^2)
  refine ⟨hu,(integral_mono hu.int h (fun w => hp.weighted ht (fun i => Y i w))).trans ?_⟩
  rw [integral_const_mul,integral_finsetSum _ hv]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (sq_nonneg _)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hy i (Finset.mem_range.mp hi)).bound
    (sub_nonneg.mpr (hp.mono i.le_succ))

def expSum (π : ℕ → ℝ) (N : ℕ) (c : ℝ) :=
  ∑ i ∈ Finset.range N, (π (i+1)-π i) * Real.exp (c*π i)

theorem Partition.exp_nonneg (hp : Partition π N t r) (c : ℝ) : 0 ≤ expSum π N c :=
  Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hp.mono i.le_succ)) (Real.exp_pos _).le

theorem Partition.exp_le (hp : Partition π N t r) (c : ℝ) :
    c * expSum π N c ≤ Real.exp (c*t) := by
  have h (i : ℕ) : c * ((π (i+1)-π i)*Real.exp (c*π i)) ≤
      Real.exp (c*π (i+1)) - Real.exp (c*π i) := by
    have hi := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (c*π (i+1)-c*π i))
      (Real.exp_pos (c*π i)).le
    rw [← Real.exp_add,sub_add_cancel] at hi
    linarith only [hi]
  rw [expSum,Finset.mul_sum]
  apply (Finset.sum_le_sum fun i _ => h i).trans
  rw [Finset.sum_range_sub (fun i => Real.exp (c*π i)),hp.endpt]
  exact sub_le_self _ (Real.exp_pos _).le

end
end Landau.Velocity.Walk
