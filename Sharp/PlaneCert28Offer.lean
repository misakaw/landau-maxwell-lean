module
public import Sharp.PlaneCert28Compare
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


variable {ρ : Measure (Space 2)} {j i : Fin 2}

def offer (hs : Standard ρ) (t : ℝ) :=
  clockPrice le_rfl hs t (chordInfo ρ 0 2 t) (clockProjection ρ t)

abbrev axis : Measure (Space 2) := Moving.frame (0 : Fin 2)
theorem axis_standard : Standard axis := Beams.standard _
theorem axis_hot : diffusivity axis 0 = 0 := Moving.base _
theorem axis_cold : diffusivity axis 1 = 2 := by
  norm_num [axis,diffusivity,Blur.frame_diag,order]

theorem beam_offer (ht : 0 < t) (j : Fin 2) :
    offer (Beams.standard j) t = offer axis_standard t := by
  obtain ⟨i,hi,hpair⟩ := Blur.Plane.pair_sum j
  have hs : Standard (Moving.frame j) := Beams.standard _
  change offer hs t = _
  rw [offer,offer,clockPrice,clockPrice,hpair,Fin.sum_univ_two]
  have h₁ :
      clockResidual le_rfl hs t j (clockProjection (Moving.frame j) t j) = reference 0 t :=
    hot_reference ht j
  have h₂ :
      clockResidual le_rfl hs t i (clockProjection (Moving.frame j) t i) = reference 1 t :=
    cold_reference ht hi
  rw [h₁,h₂]
  change _ = (clockProjection axis t 0 + _ * Real.sqrt (reference 0 t)) +
    (clockProjection axis t 1 + _ * Real.sqrt (reference 1 t))
  norm_num [axis,clockProjection,clockVarHalf,clockVar,clockTemp,chordInfo,
    Chord.meanWidth,Chord.offset,diffusivity,Blur.frame_diag,hi]

theorem rank_offer (ht : 0 < t) (hs : Standard ρ) (h : diffusivity ρ j = 0) :
    offer hs t = offer axis_standard t := by
  have he (i : Fin 2) : diagonal ρ i = diagonal (Moving.frame j) i := by
    by_cases hi : i=j
    · subst i
      norm_num [Blur.frame_diag, Blur.Plane.temp_two h.symm]
    rw [Blur.plane_side hs _ _ hi,h,Blur.frame_diag,ite_eq_right hi]
  refine Eq.trans ?_ (beam_offer ht j)
  exact chord_price_transfer le_rfl (Beams.standard j) hs ht he 0 2

theorem dissipation_offer {ξ : Curve 2} (ht : 0 < t) (hv : MomentFlow ξ) :
    dissipationAt ξ t ≤ offer (hv.normal 0 le_rfl) t := by
  have hs := hv.normal 0 le_rfl
  have h₀ : MinDiffusion (ξ 0) 0 :=
    ⟨le_rfl,zero_le_one,hs.diffusivity_nonneg le_rfl⟩
  have h := chord_price_min hv rfl hs ht h₀
  norm_num [order] at h
  exact h

#print axioms rank_offer
#print axioms dissipation_offer

end PlaneAxis

end
end Landau.Sharp
