module
public import Sharp.BlurPrice28
public import Sharp.BlurBudget28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur.Plane

open Landau.Dynamics Landau.Velocity.Atom

variable {u δ c B : ℝ} {η : Measure (Space 2)} {j i : Fin 2}

variable {ι : Type*} [Fintype ι] {A : Cloud ι 2} {ξ : Curve 2}


def ScoreBounds (A : Cloud ι 2) (j : Fin 2) (t : ℝ) : Prop :=
  tagInfo A (tagLogKernel A 0 t) j - 1/clockVar A.start t j ≤ (26/100)/(scale t)^2 ∧
  ∀ i, i ≠ j → tagInfo A (tagLogKernel A 0 t) i - 1/clockVar A.start t i ≤
    (52/100)/scale t

theorem pair_sum (j : Fin 2) :
    ∃ i : Fin 2, i ≠ j ∧ ∀ f : Fin 2 → ℝ, ∑ k, f k = f j + f i := by
  fin_cases j
  · exact ⟨1,by decide, fun f => Fin.sum_univ_two f⟩
  exact ⟨0,by decide, fun f => (Fin.sum_univ_two f).trans (add_comm _ _)⟩

theorem cone (E : Experiment 2) (ht : 0 < t) (ht' : t ≤ 1/2)
    (hn : MomentFlow ξ) (he : ξ 0 = A.start) (hs : Standard A.start)
    (hu : u = Real.exp (-2*t)) (h : 999/1000 ≤ u)
    (hd : diffusivity A.start j ≤ scale t/10000)
    (hv : deriv (Shift.cloudEnergy A j t) 1 ≤
      (1/2)*(diffusivity A.start j*scale t*tagInfo A (tagLogKernel A 0 t) j))
    (hb : ReferenceBounds t) (hI : ScoreBounds A j t) :
    dissipationAt ξ t + 2/25 ≤ 3*heat u := by
  have hu' : u < 1 := by rw [hu,Real.exp_lt_one_iff];linarith
  have H := plane_data hs j rfl (by linarith [(scale_range ht).2])
  obtain ⟨i,hi,hf⟩ := pair_sum j
  have h₀ := price E ht ht' H rfl hn he hu hv (clockProjection (Moving.frame j) t)
  rw [hf] at h₀
  have hlow := Shift.info_lower E hn he hs ht (Shift.actual_logs le_rfl hs ht)
  have h₁ := hot_cost ht hu h H rfl hd hb (hlow j) hI.1
  have h₂ := cold_cost ht hu h H rfl hd hb hi (hlow i) (hI.2 i hi)
  linarith only [h₀,h₁,h₂,gap h hu']

theorem scale_cap (ht : 0 < t) (hu : u = Real.exp (-2*t))
    (hc : dissipationAt ξ t + 2/25 ≤ 3*heat u) :
    ScaledD ξ t + 2/25*(Real.exp (2*t)-1) ≤ 3 := by
  have h : 0 < Real.exp (2*t)-1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hp : 0 < u := by rw [hu];positivity
  have hu' : u < 1 := by rw [hu,Real.exp_lt_one_iff];linarith
  have hs := sub_pos.mpr hu'
  have he : Real.exp (2*t)*u = 1 := by
    rw [hu,← Real.exp_add,show 2*t + -2*t = 0 by ring,Real.exp_zero]
  rw [ScaledD,mul_comm (2/25),← mul_add]
  refine (mul_le_mul_of_nonneg_left hc h.le).trans_eq ?_
  rw [heat]
  field_simp
  linarith only [he]

#print axioms cone
#print axioms scale_cap

end Blur.Plane

end
end Landau.Sharp
