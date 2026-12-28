module
public import Sharp.PlaneBlend28Pair
public import Sharp.PlaneTilt28Witness
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneBlend

open PlaneMix PlaneAxis PlaneBox PlaneHeat PlaneTilt
open Landau.Dynamics Landau.Velocity.Atom

variable {x y p : ℝ}

variable {ι : Type*} [Fintype ι] {A : Cloud ι 2} {i j : Fin 2} {ξ : Curve 2}

theorem shifted (P : Experiment 2) (ht : 0 < t) (hd : Sector (u t) (scale t) y)
    (hn : MomentFlow ξ) (he : ξ 0 = A.start) (hs : Standard A.start)
    (hj : scale t*y = diffusivity A.start j) (hδ : 0 < diffusivity A.start j)
    (hu : diffusivity A.start j < 1)
    (hg : deriv (Shift.cloudEnergy A j t) 1 ≤ 9/4*scale t*Real.sqrt y) :
    ScaledD ξ t ≤ 3 := by
  have H := Blur.plane_data hs j hj (hj.symm ▸ hu)
  have hf := H.estimate P (hj.symm ▸ hδ) ht ((heading hd).1.trans cutoff_upper)
    hn he j (speed (u t) (scale t)) (clockProjection (Moving.frame j) t)
  obtain ⟨i,hi,hpair⟩ := Blur.Plane.pair_sum j
  rw [hpair] at hf
  have hk := mul_le_mul_of_nonneg_left hf (scale_range ht).1.le
  have hq : scale t*speed (u t) (scale t) = u t*fraction (scale t) := by
    have hx := (scale_range ht).1
    unfold speed
    field_simp
  rw [mul_add,mul_add,← mul_assoc (scale t) (speed _ _),hq] at hk
  have h₁ := hot_part ht hd H hj hi (error_range P ht hn he hs hu j)
  have h₂ := cold_part ht hd H hj hi (error_range P ht hn he hs hu i)
  exact from_scale ht (hk.trans ((add_le_add (add_le_add h₁ h₂)
    (mul_le_mul_of_nonneg_left hg (mul_pos (interval ht).1 (positive hd).1).le)).trans (ceiling hd)))


theorem cloud_cap (P : Experiment 2) (ht : 0 < t) (hs : Standard A.start)
    (hw : PlaneHeat.Window (scale t) (diffusivity A.start j))
    (hg : deriv (Shift.cloudEnergy A j t) 1 ≤
      9/4*scale t*Real.sqrt (diffusivity A.start j/scale t)) :
    ScaledD (P.pathLaw A.start) t ≤ 3 := by
  have := hs.prob
  obtain ⟨hn,he⟩ := P.velocity_solution hs le_rfl
  have hx := (scale_range ht).1
  have hd := sector_of_window (y:=diffusivity A.start j/scale t) ht
    (by rw [mul_div_cancel₀ _ hx.ne'];exact hw)
  exact shifted P ht hd hn he hs (mul_div_cancel₀ _ hx.ne')
    ((by positivity : 0 < 5/4*(scale t)^3).trans hw.2.1)
    (hw.2.2.2.trans (by norm_num)) hg

/-- A remaining sufficient estimate for the signed label derivative.
All quantities are evaluated at the actual time and actual label law. -/
def DerivativeTest : Prop :=
  ∀ m : ℕ, m ≤ 6 → ∀ A : Cloud (Fin m) 2, Standard A.start →
    ∀ t : ℝ, 0 < t → ∀ j : Fin 2, PlaneHeat.Window (scale t) (diffusivity A.start j) →
      deriv (Shift.cloudEnergy A j t) 1 ≤ 9/4*scale t*Real.sqrt (diffusivity A.start j/scale t)

theorem sufficient (hd : DerivativeTest) : Twin.bestConstant 2 = 3 := by
  obtain ⟨ε,_,_,hh⟩ := Planar.six_point
  obtain ⟨P,_,_,_⟩ := universal_realization (d:=2) le_rfl
  exact (hh P).mpr fun m hm A hs t ht _ j _ _ hw =>
    cloud_cap P ht hs hw (hd m hm A hs t ht j hw)

theorem necessary (P : Experiment 2) (ht : 0 < t) (hs : Standard A.start)
    (hj : diffusivity A.start j ≤ 1) (hv : 3 < ScaledD (P.pathLaw A.start) t) :
    9/4*scale t*Real.sqrt (diffusivity A.start j/scale t) <
      deriv (Shift.cloudEnergy A j t) 1 := by
  have := hs.prob
  obtain ⟨hn,he⟩ := P.velocity_solution hs le_rfl
  have hw := window_of_violation Planar.beam hn ht (show diffusivity _ j ≤ 1 from
    he.symm ▸ hj) hv
  rw [he] at hw
  exact lt_of_not_ge fun hg => hv.not_ge (cloud_cap P ht hs hw hg)

#print axioms sufficient
#print axioms necessary

end PlaneBlend

end
end Landau.Sharp
