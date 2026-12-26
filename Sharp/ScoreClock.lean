module
public import Sharp.RawSecant
public import Sharp.Dominance
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open Landau.Dynamics
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {ν : Curve d} {r s a b t : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y Z : Ω → Space d}

variable {U : Channel d → Ω → ℝ} {V : Ω → Space d}

theorem score_clock (hv : MomentFlow ν) (ht : 0 < t)
    (hy : MeasurePreserving Y P (ν t)) (hu : WeakScores P Y U)
    (hc : scoreCost P (prescribed (ν 0) t) 1 U = dissipationAt ν t + d)
    {δ : ℝ} (hm : MinDiffusion (ν 0) δ) (i : Fin d) :
    (∫ ω, U (.inl i) ω ^ 2 ∂P) ≤ 1 / bandClock d δ t := by
  have hb : 0 < bandClock d δ t := lt_of_lt_of_le
    (mul_pos (scale_range ht).1 (add_pos_of_pos_of_nonneg (scale_range ht).1
      (mul_nonneg hm.1 (Real.exp_pos _).le)))
    (bandClock_lower hv.dim hm.1 hm.2.1 ht.le)
  rw [le_div_iff₀ hb,mul_comm]
  let I := ∫ ω, U (.inl i) ω ^ 2 ∂P
  have hl := ((spread_vanishes hv ht hy hu hc i).const_sub I).const_mul (bandClock d δ t)
  rw [sub_zero] at hl
  apply le_of_tendsto hl
  filter_upwards with n
  have hf := physical_clock hv ht.le hm (rescaling_reg n) i
  change bandClock d δ t * (I - (I - regR n ^ 2 * info (flowLog ν (regR n) (regS n) t) i)) ≤ 1
  rw [sub_sub_cancel,← mul_assoc,mul_comm (bandClock d δ t),mul_assoc]
  have h := rescaling_reg n
  exact (mul_le_mul_of_nonneg_left hf (sq_nonneg _)).trans (by linarith [h.2.1,h.2.2])

end
end Landau.Sharp
