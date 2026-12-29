module
public import Sharp.SplitHeat29CoolHeatWindow
public import Sharp.SplitHeat29CoolRate
public import Sharp.SplitHeat29BandTime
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
open Band (wall wall_deriv)
variable {t T δ j a g : ℝ} {p : Tray}

theorem walls (ht : 0 ≤ t) (hy : scale t ≤ 1/2) (hj : j ∈ Ioc (0:ℝ) (1/3)) :
    decay (1+j) t ∈ Icc (wall j 2 t) (wall j 3 t) := by
  rcases ht.eq_or_lt with ht|ht
  · simp [← ht,wall,scale,decay]
  have hj' : 0 ≤ 1+j := by linarith only [hj.1]
  constructor
  · refine Rectangle.compare ht (2*(1+j)) ?_ (wall_deriv j 2) (decay_deriv (1+j)) ?_
    · simp [wall,scale,decay]
    intro s _
    have h : 0 ≤ 1-j := by linarith only [hj.2]
    unfold wall
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg hj.1.le hj') h)
      (sq_nonneg (scale s))]
  refine Rectangle.compare ht (2*(1+j)) ?_ (decay_deriv (1+j)) (wall_deriv j 3) ?_
  · simp [wall,scale,decay]
  intro s hs
  have h : 0 ≤ 2-3*(1-j)*scale s := by
    linarith only [(increases hs.2.le).trans hy,mul_pos hj.1 (positive hs.1)]
  unfold wall
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg hj.1.le hj') (positive hs.1).le) h]

theorem wall_input (ht : 0 ≤ t) (hy : scale t ≤ 1/2) (hj : j ∈ Ioc (0:ℝ) (1/3)) :
    ∃ a ∈ Icc (2:ℝ) 3, decay (1+j) t = wall j a t := by
  have hc : Continuous fun a => wall j a t := by unfold wall; fun_prop
  obtain ⟨a,ha,h⟩ := intermediate_value_Icc (by norm_num : (2:ℝ) ≤ 3) hc.continuousOn
    (walls ht hy hj)
  exact ⟨a,ha,h.symm⟩

#print axioms wall_input

structure Feed (d : ℕ) (δ T t : ℝ) (p : Tray) (g a : ℝ) : Prop where
  dim : 4 ≤ d
  time : t ∈ Ioc 0 T
  good : p.Good
  current : scale t = p.s
  last : scale T = p.y
  rank : beta d = p.j
  width : δ = p.D
  heat : g ∈ Icc (1/6:ℝ) (13/60)
  price : a ∈ Icc (2:ℝ) 3
  temp : thermalFactor d t = p.R g
  input : back d T t = wall p.j a (T-t)

theorem feed (hd : 4 ≤ d) (ht : t ∈ Ioc 0 T) (hy : scale T ∈ Icc (1/3:ℝ) (1/2))
    (hw : δ ∈ Icc (0:ℝ) (1/4)) :
    ∃ p g a, Feed d δ T t p g a := by
  have hs := positive ht.1
  have he := increases ht.2
  have hp := hs.trans_le he
  have hj := Rectangle.small hd
  obtain ⟨g,hg,hR⟩ := Cool.parameter hd ht.1 (he.trans hy.2)
  obtain ⟨a,ha,hb⟩ := wall_input (sub_nonneg.mpr ht.2)
    ((increases (sub_le_self T ht.1.le)).trans hy.2) hj
  let p : Tray := ⟨scale t/scale T,scale T,beta d,δ⟩
  have h : scale t = p.s := (div_mul_cancel₀ _ hp.ne').symm
  refine ⟨p,g,a,hd,ht,⟨⟨div_pos hs hp,(div_le_one hp).mpr he⟩,hy,hj,hw⟩,h,rfl,rfl,rfl,hg,ha,?_,hb⟩
  rw [hR]
  unfold Tray.R Tray.u Tray.Z Tray.width Tray.K Tray.n
  rw [← h]
  change expansion5 (beta d) g (scale t) = (1-scale t)^2 -
    beta d * (scale t * ((2-scale t)-scale t *
      (2*(1+beta d)-scale t*(2*(1+beta d)*(1+2*beta d)/3+scale t*(g-beta d*beta d/2+scale t/16)))))
  unfold expansion5
  ring

namespace Feed
variable (v : Feed d δ T t p g a)
include v

theorem two : 2 ≤ d := by have := v.dim; omega

theorem q : order d = 1/p.j := by
  rw [← v.rank,beta,one_div_one_div]

theorem d_eq : (d:ℝ) = 1+1/p.j := by
  rw [← v.q,order]
  ring

theorem rel : relaxationRate d = 4*p.n := by
  rw [speed v.two,v.rank]
  rfl

theorem unit : Real.exp (-2*t) = p.u := by
  rw [Tray.u,← v.current,scale,sub_sub_cancel]

theorem final_unit : Real.exp (-2*T) = p.U := by
  rw [Tray.U,← v.last,scale,sub_sub_cancel]

theorem clock_c : Orbit.clock.c t = 1/p.u := by
  change Real.exp (2*t) = 1/p.u
  rw [← v.unit,neg_mul,Real.exp_neg,one_div,inv_inv]

theorem clock_u : Orbit.clock.u t = p.s/(2*p.u) := by
  rw [clk,v.current]
  rfl

theorem slow : Real.exp (2*(t-T)) = p.U/p.u := by
  rw [← v.unit,← v.final_unit,← Real.exp_sub]
  congr 1
  ring

theorem gap : scale (T-t) = (p.y-p.s)/p.u := by
  have he : p.u ≠ 0 := v.good.u0.ne'
  rw [scale,show (-2:ℝ)*(T-t) = 2*(t-T) by ring,v.slow]
  field_simp
  unfold Tray.u Tray.U
  ring

theorem back_eq : back d T t = 1-p.n*p.J a/p.u^2 := by
  have := v.good.u0
  rw [v.input,wall,v.gap]
  unfold Tray.J Tray.n
  field_simp

theorem rapid : Real.exp (fast d*(t-T)) = p.U/p.u*(1-p.n*p.J a/p.u^2) := by
  rw [← v.back_eq,← v.slow,back,decay,← Real.exp_add]
  unfold fast beta
  congr 1
  ring

end Feed
#print axioms feed
#print axioms Feed.rapid

end Cool

end SplitHeat
end Dual
end
end Landau.Sharp
