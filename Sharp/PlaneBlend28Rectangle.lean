module
public import Sharp.PlaneBlend28Early
public import Sharp.PlaneBlend28Sharp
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


variable {ι : Type*} [Fintype ι] {A : Cloud ι 2} {j : Fin 2}

/-- A finite difference at two strictly positive times, with the
transverse label multiplier restricted to [0,1]. -/
def Rect (A : Cloud ι 2) (j : Fin 2) (t y : ℝ) : Prop :=
  ∀ r ∈ Ioo 0 t, ∀ b ∈ Ico (0:ℝ) 1,
    (energy A j t y t 1 - energy A j t y t b) -
      (energy A j t y r 1 - energy A j t y r b) ≤
        9/4*(scale t-scale r)*Real.sqrt y*(1-b)

theorem secant_limit (hs : Standard A.start) (ht : 0 < t) (hy : y ∈ Ioo (0:ℝ) 1)
    (hj : scale t*y = diffusivity A.start j) (hc : Rect A j t y) (hb : b ∈ Ico (0:ℝ) 1) :
    Shift.cloudEnergy A j t 1 - Shift.cloudEnergy A j t b ≤
      9/4*scale t*Real.sqrt y*(1-b) := by
  by_contra! h
  let ε := (Shift.cloudEnergy A j t 1 - Shift.cloudEnergy A j t b -
    9/4*scale t*Real.sqrt y*(1-b))/2
  have hε : 0 < ε := half_pos (sub_pos.mpr h)
  have hn : ∀ᶠ r in 𝓝[>] (0:ℝ), r < t := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)
  obtain ⟨r,he,hr,h₀⟩ := ((small_increment hs ht hy hj hε).and
    (hn.and self_mem_nhdsWithin)).exists
  have ht' := hc r ⟨h₀,hr⟩ b hb
  rw [at_target hs ht hj] at ht'
  have hd := mul_nonneg (mul_nonneg (scale_range (show 0 < r from h₀)).1.le
    (Real.sqrt_nonneg y)) (sub_nonneg.mpr hb.2.le)
  have hf := he b ⟨hb.1,hb.2.le⟩
  unfold ε at hf
  linarith only [h,ht',hd,hf]

theorem derivative_of_rect (hs : Standard A.start) (ht : 0 < t)
    (hw : PlaneHeat.Window (scale t) (diffusivity A.start j))
    (hc : Rect A j t (diffusivity A.start j/scale t)) :
    deriv (Shift.cloudEnergy A j t) 1 ≤ 9/4*scale t*Real.sqrt (diffusivity A.start j/scale t) := by
  have hx := (scale_range ht).1
  have hj := mul_div_cancel₀ (diffusivity A.start j) hx.ne'
  have hd := sector_of_window (y:=diffusivity A.start j/scale t) ht
    (by rw [hj];exact hw)
  have hu := (heading hd).1.trans cutoff_upper
  have hy : diffusivity A.start j/scale t ∈ Ioo (0:ℝ) 1 := by
    exact ⟨div_pos ((by positivity : 0 < 5/4*(scale t)^3).trans hw.2.1) hx,
      by linarith only [hd.2.2,hx]⟩
  have hf := HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ =>
    (Shift.dilation_diff le_rfl hs ht hu j (A.z k) zero_le_one).hasDerivAt.const_mul (A.p k))
  exact left_derivative hf.differentiableAt (fun _ hb => secant_limit hs ht hy hj hc hb)

def RectangleTest : Prop :=
  ∀ m : ℕ, m ≤ 6 → ∀ A : Cloud (Fin m) 2, Standard A.start →
    ∀ t : ℝ, 0 < t → ∀ j : Fin 2, PlaneHeat.Window (scale t) (diffusivity A.start j) →
      Rect A j t (diffusivity A.start j/scale t)

theorem rectangle_sufficient (hc : RectangleTest) : Twin.bestConstant 2 = 3 :=
  sufficient (fun m hm A hs t ht j hw => derivative_of_rect hs ht hw (hc m hm A hs t ht j hw))

#print axioms rectangle_sufficient

end PlaneBlend

end
end Landau.Sharp
