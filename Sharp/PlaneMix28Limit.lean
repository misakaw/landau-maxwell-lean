module
public import Sharp.PlaneMix28Base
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


theorem variance_hot (t : ℝ) : variance 0 t = C t := by rw [variance,blend];ring
theorem variance_cold (t : ℝ) : variance 2 t = E t := by rw [variance,blend];ring
theorem residual_hot (t : ℝ) : residual 0 t = hotCap t := by
  simp [residual,blend,hotCost]
theorem residual_cold (t : ℝ) : residual 2 t = coldCap t := by
  norm_num [residual,blend,coldCost]

theorem excess_axis (ht : 0 < t) :
    excess 0 t = linHotExcess (chi t) ∧ excess 2 t = linColdExcess (chi t) := by
  have hu : chi t < 1 := sub_lt_self _ (Real.exp_pos _)
  obtain ⟨hm,hp,hC,hE⟩ := rank_one_positive_denominators (chi_pos ht) hu
  have h := rank_one_chord_excess_coordinates (t:=t) axis_hot axis_cold rfl
    hm.ne' hp.ne' hC.ne' hE.ne'
  have he := info_eq axis 0 t
  have hf := info_eq axis 1 t
  rw [axis_hot,sub_zero] at he
  rw [axis_cold,sub_self] at hf
  have hw : chordInfo axis 2 0 t 1 = chordInfo axis 0 2 t 1 := by
    unfold chordInfo
    rw [add_comm,mul_comm]
  rw [hw] at hf
  rw [excess,excess,← he,← hf,variance_hot,variance_cold]
  exact h

theorem cap_scale (ht : 0 < t) (hu : chi t ≤ 1/5) :
    (chi t)^2*hotCap t = linPactual (chi t) (remainder t) ∧
    (chi t)^2*coldCap t = linQactual (chi t) (remainder t) := by
  have hx := chi_pos ht
  have hy : 0 < remainder t := by linarith [(rem_bounds ht hu).1]
  have hH : 0 < remH (chi t) (remainder t) := by rw [remH];positivity
  obtain ⟨hp,hq⟩ := linear_scale_envelopes _ _ hH.ne'
  rw [hp,hq,rem_reconstruct ht,hotCap,coldCap]
  constructor <;> ring

theorem total_zero (ht : 0 < t) (hu : chi t ≤ 1/5) : total 0 t < 3*u t := by
  have hx := chi_pos ht
  have hs : 0 < scale t := (scale_range ht).1
  obtain ⟨_,hg,hr⟩ := scalar_positive hx hu
  obtain ⟨_,_,hC,hE⟩ := rank_one_positive_denominators hx (by linarith)
  obtain ⟨ha,he⟩ := cap_scale ht hu
  have hh := root_comparison hg.le ha.le
  have hi := root_comparison hr.le he.le
  rw [Real.sqrt_sq hx.le] at hh hi
  have hc := strict_budget ht hu
  have hm := rank_one_gap_projection (t:=t) axis_hot axis_cold rfl hC.ne' hE.ne'
  rw [projection_eq,projection_eq,axis_hot,axis_cold] at hm
  have hsc : linS (chi t) = scale t := (rank_one_coordinate_polynomials (t:=t) rfl).2.2.1.symm
  have hst : PlaneAxis.s t = scale t := rfl
  rw [hm,hst,hsc] at hc
  obtain ⟨hk,hl⟩ := excess_axis ht
  apply lt_of_mul_lt_mul_left _ hx.le
  rw [total,sub_zero,charge,charge,residual_hot,residual_cold,hk,hl]
  linarith only [hc,mul_le_mul_of_nonneg_left hh hs.le,mul_le_mul_of_nonneg_left hi hs.le]

#print axioms total_zero

end PlaneMix

end
end Landau.Sharp
