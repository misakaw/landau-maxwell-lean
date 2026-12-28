module
public import Sharp.PlaneMix28Continuity
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneMix

open Landau.Dynamics Landau.Velocity.Atom PlaneAxis

variable {ρ : Measure (Space 2)} {ξ : Curve 2} {z : ℝ} {j i : Fin 2}


def cutoff := -Real.log (4/5)

theorem cutoff_pos : 0 < cutoff :=
  neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))

theorem chi_cutoff : chi cutoff = 1/5 := by
  rw [cutoff,chi,neg_neg,Real.exp_log (by norm_num : (0:ℝ) < 4/5)]
  norm_num

theorem scale_cutoff : scale cutoff = 9/25 := by
  rw [scale,show -2*cutoff = -cutoff + -cutoff by ring,Real.exp_add,
    cutoff,neg_neg,Real.exp_log (by norm_num : (0:ℝ) < 4/5)]
  norm_num

theorem total_cont (ht : 0 < t) :
    ContinuousAt (fun p : ℝ × ℝ => total p.1 p.2) (0,t) := by
  have h₁ := charge_cont (a₀:=(0,t)) (X:=fun p : ℝ × ℝ => p.1) (Y:=fun p => p.2)
    continuousAt_fst continuousAt_snd ht (Or.inl rfl)
  have h₂ := charge_cont (a₀:=(0,t)) (X:=fun p : ℝ × ℝ => 2-p.1) (Y:=fun p => p.2)
    (continuousAt_const.sub continuousAt_fst) continuousAt_snd ht (Or.inr (sub_zero _))
  exact ContinuousAt.mul (by unfold scale;fun_prop) (h₁.add h₂)

theorem compact_margin (ha : 0 < a) :
    ∀ᶠ z in 𝓝 (0:ℝ), ∀ t ∈ Icc a cutoff, total z t < 3*u t := by
  apply IsCompact.eventually_forall_of_forall_eventually isCompact_Icc
  intro t ht
  have hp := ha.trans_le ht.1
  have hg := total_zero hp ((chi_mono ht.2).trans_eq chi_cutoff)
  have hc : ContinuousAt (fun p : ℝ × ℝ => 3*u p.2) (0,t) := by unfold u;fun_prop
  exact (total_cont hp).eventually_lt hc hg

/-- Uniform in time on a compact interval away from the singular endpoint. -/
theorem uniform_margin (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ z ∈ Icc 0 ε,
      ∀ t ∈ Icc a cutoff, total z t < 3*u t := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp (compact_margin ha)
  refine ⟨min (r/2) (1/2),by positivity,by linarith [min_le_right (r/2) (1/2)],?_⟩
  intro z hz
  apply hb
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hz.1]
  linarith [hz.2.trans (min_le_left (r/2) (1/2))]

#print axioms uniform_margin

end PlaneMix

end
end Landau.Sharp
