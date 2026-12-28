module
public import Sharp.BlurVerified28
public import Sharp.BlurTemps28
public import Sharp.ChordPriceTransfer28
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


theorem zero_side (ht : 0 < t) (hs : Standard η) (hj : 0 = diffusivity η j)
    (i : Fin 2) : sideMix η j i t t = 0 ∧ sideHalf η j i t = 0 := by
  by_cases he : i=j
  · subst i
    simpa using hot_side ht rfl hj
  simpa using cold_side hs ht rfl hj he

theorem endpoint_cost (ht : 0 < t)
    (H : Interpolation (Moving.frame j) η a 0) (hj : 0 = diffusivity η j)
    (i : Fin 2) (I c B : ℝ) :
    cost H t j i c B I = clockProjection η t i + Real.sqrt (I-1/clockVar η t i) *
      Real.sqrt (clockResidual le_rfl H.input t i B) := by
  have hm (k : Fin 2) : diagonal η k = diagonal (Moving.frame j) k := by
    rw [H.diag,H.blend]
    ring
  have hx := clock_speed_transfer le_rfl H.ref H.input ht hm i
  have hr : clockResidual le_rfl H.ref t i B = clockResidual le_rfl H.input t i B := by
    simp only [clockResidual,clockVar,clockVarHalf,clockTemp,hx,hm]
  obtain ⟨h₁,h₂⟩ := zero_side ht H.input hj i
  simp only [cost,extra,h₁,h₂,hr,clockProjection,mul_zero,zero_mul,sub_zero,add_zero,one_mul]

theorem endpoint_price (E : Experiment 2) (ht : 0 < t)
    (H : Interpolation (Moving.frame j) A.start a 0) (hj : 0 = diffusivity A.start j)
    (hn : MomentFlow ξ) (he : ξ 0 = A.start) (c : ℝ) (B : Space 2) :
    dissipationAt ξ t ≤ ∑ i, cost H t j i c (B i) (tagInfo A (tagLogKernel A 0 t) i) := by
  simp only [endpoint_cost ht H hj]
  exact tag_price E hn he H.input ht (Shift.actual_logs le_rfl H.input ht)
    (fun _ => le_rfl) B

#print axioms endpoint_price

end Blur.Plane

end
end Landau.Sharp
