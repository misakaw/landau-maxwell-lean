module
public import Sharp.PeakEntropy28
public import Sharp.MovingDrop28
public import Mathlib.Analysis.Convex.Deriv
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Peak

open Landau.Velocity.Atom Landau.Dynamics

variable {m : ℕ} {A : Cloud (Fin m) d}


theorem upper_flow (hv : MomentFlow ν) (ha : 0 < a) (hab : a < b) :
    entropyAt ν a - entropyAt ν b ≤ (b-a)*dissipationAt ν a := by
  have hw := hv.toNormalizedWeak.toWeak
  have hn := (hv.normal 0 le_rfl).normalized
  have hm := (hw.production_antitone (static_estimate hv.dim) hn).mono
    (show Icc a b ⊆ Ioi 0 from fun _ h => ha.trans_le h.1)
  have hi : IntegrableOn (dissipationAt ν) (Icc a b) := hm.integrableOn_isCompact isCompact_Icc
  have hc : IntegrableOn (fun _ => dissipationAt ν a) (Icc a b) :=
    continuousOn_const.integrableOn_Icc
  have hconst : (∫ _ in Icc a b, dissipationAt ν a) = (b-a)*dissipationAt ν a := by
    rw [setIntegral_const,Real.volume_real_Icc_of_le hab.le,smul_eq_mul]
  rw [hw.entropy_balance (static_estimate hv.dim) hn ha hab,← hconst]
  exact setIntegral_mono_on hi hc measurableSet_Icc
    (fun x hx => hm (left_mem_Icc.mpr hab.le) hx hx.1)

theorem slope_flow (hv : MomentFlow ν) (ha : 0 < a) (hab : a < b) (hbt : b < t) :
    (entropyAt ν b - entropyAt ν a)/(b-a) ≤ (entropyAt ν t - entropyAt ν b)/(t-b) := by
  apply le_trans (b := -dissipationAt ν b)
  · rw [div_le_iff₀ (sub_pos.mpr hab)]
    linarith [Moving.budget_drop hv ha hab]
  · rw [le_div_iff₀ (sub_pos.mpr hbt)]
    linarith [upper_flow hv (ha.trans hab) hbt]

variable [NeZero d] {x : Point m d}

/-- The limit has one-sided entropy derivatives everywhere on positive time. -/
theorem convex_entropy (hd : 2 ≤ d) (hx : Approachable x) :
    ConvexOn ℝ (Ioi (0:ℝ)) (entropyAt (lawAt x)) := by
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  obtain ⟨B,hs,hu⟩ := hx
  have h := entropy_limit hd E hs hu
  refine convexOn_of_slope_mono_adjacent (convex_Ioi _) ?_
  intro a b t ha ht hab hbt
  have hb := h b (lt_trans ha hab)
  apply le_of_tendsto_of_tendsto ((hb.sub (h a ha)).div_const (b-a)) (((h t ht).sub hb).div_const (t-b))
  exact Eventually.of_forall fun n => slope_flow (E.velocity_solution (hs n) hd).1 ha hab hbt

def value (x : Point m d) (t : ℝ) : ℝ :=
  -(Real.exp (2*t)-1) * derivWithin (entropyAt (lawAt x)) (Iio t) t

def quotient (x : Point m d) (t a : ℝ) : ℝ :=
  (Real.exp (2*t)-1) * (entropyAt (lawAt x) a - entropyAt (lawAt x) t) / (t-a)

theorem value_limit (hd : 2 ≤ d) (hx : Approachable x) (ht : 0 < t) :
    Tendsto (quotient x t) (𝓝[<] t) (𝓝 (value x t)) := by
  have hi : t ∈ interior (Ioi (0:ℝ)) := by rw [isOpen_Ioi.interior_eq]; exact ht
  have h := (convex_entropy hd hx).hasDerivWithinAt_leftDeriv_of_mem_interior hi
  have hs := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp h
  apply (hs.const_mul (-(Real.exp (2*t)-1))).congr'
  filter_upwards with a
  rw [quotient,slope_comm,slope_def_field]
  ring

#print axioms value_limit

end Peak

end
end Landau.Sharp
