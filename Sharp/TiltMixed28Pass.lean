module
public import Sharp.TiltMixed28Compact
public import Sharp.PlaneBlend28Rectangle
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace TiltMixed

open Landau.Dynamics Landau.Velocity.Atom

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}


open PlaneAxis PlaneHeat PlaneTilt PlaneBlend

variable {ι : Type*} [Fintype ι] {A : Cloud ι 2} {j : Fin 2} {x y : ℝ}

def Approximation (a x b y J : ℝ) : Prop :=
  ∃ F G K : ℕ → ℝ → ℝ → ℝ,
    (∀ n, Derivatives (F n) (G n) (K n) a x b) ∧
    Tendsto (fun n => increment (F n) a x b) atTop (𝓝 J) ∧ AtPoints K a x b y

def Approximated (A : Cloud ι 2) (j : Fin 2) (t y : ℝ) : Prop :=
  ∀ r ∈ Ioo 0 t, ∀ b ∈ Ico (0:ℝ) 1,
    Approximation (scale r) (scale t) b y (increment (energy A j t y) r t b)

theorem scale_strict (hr : r < t) : scale r < scale t := by
  unfold scale
  exact sub_lt_sub_left (Real.exp_lt_exp.mpr (by linarith)) _

theorem increment_bound (hr : r ∈ Ioo 0 t) (hb : b ∈ Ico (0:ℝ) 1) (hx : scale t < 3/25)
    (hc : Approximated A j t y) :
    increment (energy A j t y) r t b ≤ 9/4*scale t*Real.sqrt y*(1-b) := by
  obtain ⟨_,_,_,hd,hl,hu⟩ := hc r hr b hb
  apply (pass (scale_strict hr.2) hb.2 hd hl hu).trans
  have h := primitive_le (x:=scale t) ⟨(scale_range (hr.1.trans hr.2)).1.le,hx.le⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((sub_le_self _ (primitive_nonneg (scale_range hr.1).1.le)).trans h)
      (Real.sqrt_nonneg y)) (sub_nonneg.mpr hb.2.le)

theorem secant_bound (hs : Standard A.start) (ht : 0 < t) (hy : y ∈ Ioo (0:ℝ) 1)
    (hj : scale t*y = diffusivity A.start j) (hx : scale t < 3/25)
    (hc : Approximated A j t y) (hb : b ∈ Ico (0:ℝ) 1) :
    Shift.cloudEnergy A j t 1 - Shift.cloudEnergy A j t b ≤
      9/4*scale t*Real.sqrt y*(1-b) := by
  by_contra! h
  let ε := (Shift.cloudEnergy A j t 1 - Shift.cloudEnergy A j t b -
    9/4*scale t*Real.sqrt y*(1-b))/2
  have hε : 0 < ε := half_pos (sub_pos.mpr h)
  have hn : ∀ᶠ r in 𝓝[>] (0:ℝ), r < t := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)
  obtain ⟨r,he,hr,h₀⟩ := ((small_increment hs ht hy hj hε).and
    (hn.and self_mem_nhdsWithin)).exists
  have hi := increment_bound (r:=r) ⟨h₀,hr⟩ hb hx hc
  rw [increment,at_target hs ht hj] at hi
  have hf := he b ⟨hb.1,hb.2.le⟩
  unfold ε at hf
  linarith only [h,hi,hf]

theorem derivative_of_approximation (hs : Standard A.start) (ht : 0 < t)
    (hw : PlaneHeat.Window (scale t) (diffusivity A.start j))
    (hc : Approximated A j t (diffusivity A.start j/scale t)) :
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
  exact left_derivative hf.differentiableAt (fun _ hb => secant_bound hs ht hy hj hw.1 hc hb)

/-- The interpolation variables are positive. Only the four entropy
values at the corners enter the convergence requirement. -/
def ApproximationTest : Prop :=
  ∀ m : ℕ, m ≤ 6 → ∀ A : Cloud (Fin m) 2, Standard A.start →
    ∀ t : ℝ, 0 < t → ∀ j : Fin 2, PlaneHeat.Window (scale t) (diffusivity A.start j) →
      Approximated A j t (diffusivity A.start j/scale t)

theorem sufficient (hc : ApproximationTest) : Twin.bestConstant 2 = 3 :=
  PlaneBlend.sufficient (fun m hm A hs t ht j hw =>
    derivative_of_approximation hs ht hw (hc m hm A hs t ht j hw))

#print axioms sufficient

end TiltMixed

end
end Landau.Sharp
