module
public import Sharp.PlaneMix28Data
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


def hotCap (t : ℝ) := t^2*(31/5-22*t+46*t^2-49*t^3)
def coldCap (t : ℝ) := t*(11-40*t+77*t^2-87*t^3)

def hotCost (t b : ℝ) := hotCap t + variance 0 t * (b-projection 0 t)^2
def coldCost (t b : ℝ) := coldCap t + variance 2 t * (b-projection 2 t)^2
def residual (z t : ℝ) :=
  blend z (hotCost t (projection z t)) (coldCost t (projection z t))

def charge (z t : ℝ) :=
  projection z t + Real.sqrt (excess z t) * Real.sqrt (residual z t)

def total (z t : ℝ) := scale t * (charge z t + charge (2-z) t)

/-- Comparison with the actual projected residuals, before changing
the projection to that of the interpolated input. -/
theorem caps (ht : 0 < t) (hb : Compared t) :
    reference 0 t ≤ hotCap t ∧ reference 1 t ≤ coldCap t := by
  obtain ⟨hp,hq⟩ := hb
  rw [linPbar,rem_reconstruct ht] at hp
  rw [linQbar,rem_reconstruct ht] at hq
  constructor
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
    exact hp.trans_eq (by unfold hotCap;ring)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  exact hq.trans_eq (by unfold coldCap;ring)

theorem hot_bound (ht : 0 < t) (hb : Compared t) (j : Fin 2) (b : ℝ) :
    clockResidual le_rfl (Beams.standard j) t j b ≤ hotCost t b := by
  have hs : Standard (Moving.frame j) := Beams.standard j
  change clockResidual le_rfl hs t j b ≤ _
  rw [clock_complete_square le_rfl hs ht]
  have he : clockResidual le_rfl hs t j (clockProjection (Moving.frame j) t j) =
      reference 0 t := hot_reference ht j
  rw [he,variance_eq,projection_eq,Moving.base,hotCost]
  exact add_le_add_left (caps ht hb).1 _

theorem cold_bound (ht : 0 < t) (hb : Compared t) (hi : i ≠ j) (b : ℝ) :
    clockResidual le_rfl (Beams.standard j) t i b ≤ coldCost t b := by
  have hs : Standard (Moving.frame j) := Beams.standard j
  change clockResidual le_rfl hs t i b ≤ _
  rw [clock_complete_square le_rfl hs ht]
  have he : clockResidual le_rfl hs t i (clockProjection (Moving.frame j) t i) =
      reference 1 t := cold_reference ht hi
  have hm : diffusivity (Moving.frame j) i = 2 := by
    rw [Moving.other hi]
    norm_num [order]
  rw [he,variance_eq,projection_eq,hm,coldCost]
  exact add_le_add_left (caps ht hb).2 _

#print axioms hot_bound
#print axioms cold_bound

end PlaneMix

end
end Landau.Sharp
