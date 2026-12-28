module
public import Sharp.TangentNoise28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Tangent

open ProbabilityTheory Landau.Velocity.Atom
open scoped NNReal

variable {q : ℕ} {j : Fin (q+1)} {v x : Space (q+1)} {c θ : ℝ}


def delta (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
def tick (n k : ℕ) : ℝ := (k:ℝ)*delta n

theorem delta_pos (n : ℕ) : 0 < delta n := by unfold delta; positivity
theorem tick_nonneg (n k : ℕ) : 0 ≤ tick n k := mul_nonneg (Nat.cast_nonneg _) (delta_pos n).le
theorem tick_mono (n : ℕ) : Monotone (tick n) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (delta_pos n).le

@[simp] theorem tick_zero (n : ℕ) : tick n 0 = 0 := by simp [tick]
@[simp] theorem tick_end (n : ℕ) : tick n (n+1) = 1 := by
  rw [tick,delta,Nat.cast_add,Nat.cast_one]
  field_simp

theorem tick_gap (n k : ℕ) : tick n (k+1) - tick n k = delta n := by
  rw [tick,tick,Nat.cast_add,Nat.cast_one]
  ring

theorem delta_limit : Tendsto delta atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def scaledTick (t : ℝ) (n k : ℕ) := t*tick n k

theorem scaled_partition (ht : 0 ≤ t) (hr : 0 < r) :
    ∀ᶠ n in atTop, Partition (scaledTick t n) (n+1) t r := by
  have he : Tendsto (fun n => t*delta n) atTop (𝓝 0) := by
    simpa using delta_limit.const_mul t
  filter_upwards [he.eventually (gt_mem_nhds hr)] with n hn
  refine ⟨by simp [scaledTick],by simp [scaledTick],
    fun _ _ hk => mul_le_mul_of_nonneg_left (tick_mono n hk) ht,?_⟩
  intro i _
  rw [scaledTick,scaledTick,← mul_sub,tick_gap]
  exact le_of_lt hn

theorem tick_partition (hr : 0 < r) :
    ∀ᶠ n in atTop, Partition (tick n) (n+1) 1 r := by
  filter_upwards [delta_limit.eventually (gt_mem_nhds hr)] with n hn
  exact ⟨tick_zero n,tick_end n,tick_mono n,fun i _ => (tick_gap n i).trans_le (le_of_lt hn)⟩

end Tangent

end
end Landau.Sharp
