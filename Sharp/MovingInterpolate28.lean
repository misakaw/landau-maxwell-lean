module
public import Sharp.MovingFrame28
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.Compactification.OnePoint.Basic
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Moving

open Landau.Velocity.Atom

variable {j i k : Fin d} {v w : Space d}


def tick (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem tick_pos (n : ℕ) : 0 < tick n := by unfold tick; positivity
theorem tick_le (n : ℕ) : tick n ≤ 1 := by
  unfold tick
  exact div_le_self zero_le_one (by simp)

theorem tick_lim : Tendsto tick atTop (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall tick_pos⟩

def clock : C(OnePoint ℕ, ℝ) :=
  OnePoint.continuousMapMkNat tick 0 tendsto_one_div_add_atTop_nhds_zero_nat

theorem clock_closed : IsClosedEmbedding clock := by
  apply Continuous.isClosedEmbedding clock.continuous
  rintro (_ | n) (_ | m) he
  · rfl
  · exact False.elim ((tick_pos m).ne he)
  · exact False.elim ((tick_pos n).ne' he)
  · change tick n = tick m at he
    simp only [tick,one_div,inv_inj,add_left_inj,Nat.cast_inj] at he
    rw [he]

/-- Any convergent sequence of coefficient vectors has a continuous
interpolant. This only parametrizes a sequence, placing no regularity
condition on the input data as a function of physical time. -/
theorem interpolate {Y : Type} [TopologicalSpace Y] [TietzeExtension.{0,0} Y]
    {f : ℕ → Y} {y : Y} (hf : Tendsto f atTop (𝓝 y)) :
    ∃ F : ℝ → Y, Continuous F ∧ F 0 = y ∧ ∀ n, F (tick n) = f n := by
  obtain ⟨F,hF⟩ := ContinuousMap.exists_extension clock_closed
    (OnePoint.continuousMapMkNat f y hf)
  exact ⟨F,F.continuous,DFunLike.congr_fun hF OnePoint.infty,
    fun n => DFunLike.congr_fun hF (OnePoint.some n)⟩

#print axioms interpolate

end Moving

end
end Landau.Sharp
