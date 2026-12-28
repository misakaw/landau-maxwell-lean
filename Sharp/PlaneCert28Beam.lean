module
public import Sharp.PlaneCert28Offer
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneAxis

open Landau.Dynamics Landau.Velocity.Atom


theorem root_comparison {I X Y Z : ℝ} (hi : 0 ≤ I) (h : X^2*Y ≤ Z) :
    Real.sqrt I * Real.sqrt (X^2) * Real.sqrt Y ≤ Real.sqrt (I*Z) := by
  rw [mul_assoc,← Real.sqrt_mul (sq_nonneg _),← Real.sqrt_mul hi]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h hi)

theorem Compared.price (ht : 0 < t) (hu : chi t ≤ 1/5) (hb : Compared t) :
    scale t * offer axis_standard t < 3 * u t := by
  have hx := chi_pos ht
  have hs : 0 < s t := (scale_range ht).1
  have hc := strict_budget ht hu
  obtain ⟨hbm,hbp,hC,hE⟩ := rank_one_positive_denominators hx (by linarith)
  obtain ⟨hp,hq⟩ := rank_one_chord_excess_coordinates (t:=t) axis_hot axis_cold rfl
    hbm.ne' hbp.ne' hC.ne' hE.ne'
  have h := rank_one_price_identity le_rfl axis_standard ht axis_hot axis_cold
  rw [hp,hq] at h
  obtain ⟨_,hg,hr⟩ := scalar_positive hx hu
  obtain ⟨ha,he⟩ := hb.rescaled ht hu
  have hh := root_comparison hg.le ha
  have hi := root_comparison hr.le he
  rw [rank_one_gap_projection axis_hot axis_cold rfl hC.ne' hE.ne',
    ← (rank_one_coordinate_polynomials (t:=t) rfl).2.2.1] at hc
  apply lt_of_mul_lt_mul_left _ hx.le
  change chi t * (s t * offer axis_standard t) < _
  rw [mul_left_comm,offer,h]
  linarith! only [hc,mul_le_mul_of_nonneg_left hh hs.le,mul_le_mul_of_nonneg_left hi hs.le]

theorem scaled_strict {ξ : Curve 2}
    (h : scale t * dissipationAt ξ t < 3 * u t) : ScaledD ξ t < 3 := by
  have hp : 0 < u t := Real.exp_pos _
  have he : u t * Real.exp (2*t) = 1 := by
    rw [u,← Real.exp_add,show -2*t + 2*t = 0 by ring,Real.exp_zero]
  have hr : u t * (Real.exp (2*t)-1) = scale t := by rw [mul_sub,he,mul_one];rfl
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [ScaledD,← mul_assoc,hr,mul_comm _ 3]
  exact h

theorem Compared.rank_cap {ξ : Curve 2} {j : Fin 2} (hv : MomentFlow ξ)
    (ht : 0 < t) (hu : chi t ≤ 1/5) (hb : Compared t) (hj : diffusivity (ξ 0) j = 0) :
    ScaledD ξ t < 3 := by
  have ho := dissipation_offer ht hv
  rw [rank_offer ht (hv.normal 0 le_rfl) hj] at ho
  exact scaled_strict (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left ho (scale_range ht).1.le) (hb.price ht hu))

#print axioms Compared.price
#print axioms Compared.rank_cap

end PlaneAxis

end
end Landau.Sharp
