module
public import Sharp.PlaneMix28Tube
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


/-- Convexity needed only on segments joining the two axial beams. -/
def Segment (t : ℝ) : Prop :=
  ∀ {ρ : Measure (Space 2)} (hs : Standard ρ) {i j : Fin 2}, i ≠ j →
    ∀ b : ℝ, clockResidual le_rfl hs t j b ≤
      blend (diffusivity ρ j) (clockResidual le_rfl (Beams.standard j) t j b)
        (clockResidual le_rfl (Beams.standard i) t j b)

theorem full_range (hs : Standard ρ) (j : Fin 2) : diffusivity ρ j ∈ Icc (0:ℝ) 2 := by
  refine ⟨hs.diffusivity_nonneg le_rfl j,?_⟩
  have h := hs.diag_nonneg j
  rw [Blur.Plane.temp_two (j:=j) rfl] at h
  linarith

theorem blend_mono (hz : z ∈ Icc (0:ℝ) 2) {a b c e : ℝ} (ha : a ≤ c) (hb : b ≤ e) :
    blend z a b ≤ blend z c e := by
  exact add_le_add (mul_le_mul_of_nonneg_left ha (by linarith [hz.2]))
    (mul_le_mul_of_nonneg_left hb (by linarith [hz.1]))

theorem residual_bound (ht : 0 < t) (hb : Compared t) (hv : Segment t) (hs : Standard ρ)
    (j : Fin 2) :
    clockResidual le_rfl hs t j (clockProjection ρ t j) ≤ residual (diffusivity ρ j) t := by
  obtain ⟨i,hi,_⟩ := Blur.Plane.pair_sum j
  rw [residual,projection_eq]
  exact (hv hs hi _).trans (blend_mono (full_range hs j)
    (hot_bound ht hb j _) (cold_bound ht hb hi.symm _))

theorem load (ht : 0 < t) (hb : Compared t) (hv : Segment t) (hs : Standard ρ)
    (j : Fin 2) {p : ℝ} (he : p = information (diffusivity ρ j) t) :
    clockProjection ρ t j + Real.sqrt (p-1/clockVar ρ t j) *
      Real.sqrt (clockResidual le_rfl hs t j (clockProjection ρ t j)) ≤
        charge (diffusivity ρ j) t := by
  have hr := residual_bound ht hb hv hs j
  unfold charge excess
  rw [he,variance_eq,← projection_eq]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr)
    (Real.sqrt_nonneg _)) _

theorem mixed_price (ht : 0 < t) (hb : Compared t) (hv : Segment t)
    (hs : Standard ρ) (j : Fin 2) :
    clockPrice le_rfl hs t (chordInfo ρ (diffusivity ρ j) (2-diffusivity ρ j) t)
      (clockProjection ρ t) ≤ charge (diffusivity ρ j) t + charge (2-diffusivity ρ j) t := by
  obtain ⟨i,hi,hf⟩ := Blur.Plane.pair_sum j
  rw [clockPrice,hf]
  apply add_le_add (load ht hb hv hs j (info_eq ρ j t))
  have he : chordInfo ρ (diffusivity ρ j) (2-diffusivity ρ j) t i =
      information (diffusivity ρ i) t := by
    rw [← info_eq,other hs hi,sub_sub_cancel]
    unfold chordInfo
    rw [add_comm,mul_comm]
  exact (load ht hb hv hs i he).trans_eq (by rw [other hs hi])

#print axioms mixed_price

end PlaneMix

end
end Landau.Sharp
