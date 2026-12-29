module
public import Sharp.SplitHeat29RectangleThermal
public import Sharp.Pack29CoolEval
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Cool
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreCool
open Rectangle
variable {s t j z : ℝ}

def expansion5 (j w s : ℝ) :=
  1-2*(1+j)*s+(1+j)*(1+2*j)*s^2-2*j*(1+j)*(1+2*j)*s^3/3-j*(w-j*j/2+s/16)*s^4

def excess (j w s : ℝ) :=
  2*(1+j)*(1-4*j^2)/3-(4-(2-2*j)*s)*(w-j*j/2+s/16)-s*(1-s)/16

theorem expansion5_ode (j w t : ℝ) :
    HasDerivAt (fun z => expansion5 j w (scale z))
      (2*j*(scale t)^3*excess j w (scale t)-4*(1+j)*expansion5 j w (scale t)) t := by
  have h := Chord.scale_ode t
  apply (((((h.const_mul (2*(1+j))).const_sub 1).add
    ((h.pow 2).const_mul ((1+j)*(1+2*j)))).sub
      (((h.pow 3).const_mul (2*j*(1+j)*(1+2*j))).div_const 3)).sub
        ((((h.div_const 16).const_add (w-j*j/2)).const_mul j).mul (h.pow 4))).congr_deriv
  unfold expansion5 excess
  norm_num
  ring

theorem lower_excess (hj : j ∈ Icc (0:ℝ) (1/3)) (hs : s ∈ Icc (0:ℝ) (1/2)) :
    0 ≤ excess j (1/6) s := by
  have h : 0 ≤ 4/81-71/432*s+7*s^2/48 := by
    nlinarith only [sq_nonneg (s-1/2),hs.2]
  have e : excess j (1/6) s =
      (1-3*j)*(s/48+3*s^2/16) +
      3*j*(4/81-71/432*s+7*s^2/48) +
      j*(1/3-j)*(2/3+8/3*(1/3+j)+s*(2/3-j)) := by
    unfold excess
    ring
  rw [e]
  have := hs.1
  have := hj.1
  have h1 : 0 ≤ 1-3*j := by linarith only [hj.2]
  have h2 : 0 ≤ 1/3-j := sub_nonneg.mpr hj.2
  have h3 : 0 ≤ 2/3-j := by linarith only [hj.2]
  positivity

theorem upper_excess (hj : j ∈ Icc (0:ℝ) (1/3)) (hs : s ∈ Icc (0:ℝ) (1/2)) :
    excess j (13/60) s ≤ 0 := by
  have hu : j*(1-j-4*j^2) ≤ 13/100 := by
    nlinarith only [sq_nonneg (j-11/54),mul_nonneg (sq_nonneg (j-2/9))
      (show 0 ≤ j+4/9 by linarith only [hj.1])]
  have hw : 0 ≤ s*j^2*(1-j) := mul_nonneg (mul_nonneg hs.1 (sq_nonneg j))
    (by linarith only [hj.2])
  have hz := mul_nonneg hj.1 hs.1
  unfold excess
  linarith only [hu,hw,hz,hs.2,mul_self_le_mul_self hs.1 hs.2,
    mul_nonneg hj.1 (sq_nonneg s)]

theorem both (hj : j ∈ Icc (0:ℝ) (1/3)) (hs : s ∈ Icc (0:ℝ) (1/2)) :
    2*j*s^3*excess j (13/60) s ≤ 0 ∧ 0 ≤ 2*j*s^3*excess j (1/6) s := by
  have hp := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hj.1) (pow_nonneg hs.1 3)
  exact ⟨mul_nonpos_of_nonneg_of_nonpos hp (upper_excess hj hs),
    mul_nonneg hp (lower_excess hj hs)⟩

theorem thermal_window (hd : 4 ≤ d) (ht : 0 < t) (hy : scale t ≤ 1/2) :
    thermalFactor d t ∈ Icc (expansion5 (beta d) (13/60) (scale t))
      (expansion5 (beta d) (1/6) (scale t)) := by
  have hb (s : ℝ) (hs : s ∈ Ioo 0 t) :=
    both (Ioc_subset_Icc_self (Rectangle.small hd))
      (s:=scale s) ⟨(positive hs.1).le,(increases hs.2.le).trans hy⟩
  have he := speed (d:=d) (by omega)
  constructor
  · refine compare ht (relaxationRate d) ?_ (expansion5_ode (beta d) (13/60)) (Chord.thermal_ode d) ?_
    · simp [expansion5,scale,thermalFactor]
    intro s hs
    rw [he]
    linarith only [(hb s hs).1]
  refine compare ht (relaxationRate d) ?_ (Chord.thermal_ode d) (expansion5_ode (beta d) (1/6)) ?_
  · simp [expansion5,scale,thermalFactor]
  intro s hs
  rw [he]
  linarith only [(hb s hs).2]

theorem choose_g (hj : 0 < j) (hs : 0 < s)
    (hv : z ∈ Icc (expansion5 j (13/60) s) (expansion5 j (1/6) s)) :
    ∃ w ∈ Icc (1/6:ℝ) (13/60), z = expansion5 j w s := by
  have h : 0 < j*s^4 := by positivity
  refine ⟨(expansion5 j 0 s-z)/(j*s^4),⟨?_,?_⟩,?_⟩
  · rw [le_div_iff₀ h]
    unfold expansion5 at *
    linarith only [hv.2]
  · rw [div_le_iff₀ h]
    unfold expansion5 at *
    linarith only [hv.1]
  unfold expansion5
  field_simp
  ring

theorem parameter (hd : 4 ≤ d) (ht : 0 < t) (hy : scale t ≤ 1/2) :
    ∃ w ∈ Icc (1/6:ℝ) (13/60), thermalFactor d t = expansion5 (beta d) w (scale t) :=
  choose_g (small hd).1 (positive ht) (thermal_window hd ht hy)

#print axioms parameter

end Cool

end SplitHeat
end Dual
end
end Landau.Sharp
