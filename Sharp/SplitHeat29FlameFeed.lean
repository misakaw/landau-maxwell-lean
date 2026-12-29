module
public import Sharp.SplitHeat29FlameRate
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

namespace Flame
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreFlame
open Band (mix Flat mix_sq mix_le wall wall_input elapsed ratio high major
  profile weightsAt scheme valid positive_weight match_weight vertex cold_info
  principal H0 H0_deriv width portion portion_eq tangent_sq)
open Rectangle
variable {t T δ a g : ℝ} {p : Tray}

structure Feed (d : ℕ) (δ T t : ℝ) (p : Tray) (g a : ℝ) : Prop where
  dim : 4 ≤ d
  time : t ∈ Ioc 0 T
  good : p.Good
  current : scale t = p.s
  last : scale T = p.y
  rank : beta d = p.j
  width : δ = p.D
  heat : g ∈ Icc (1/10:ℝ) (1/4)
  price : a ∈ Icc (2:ℝ) 3
  temp : thermalFactor d t = p.R g
  input : back d T t = wall p.j a (T-t)

theorem feed (hd : 4 ≤ d) (ht : t ∈ Ioc 0 T) (hy : scale T ≤ 1/10)
    (hw : δ ∈ Icc 0 ((1+beta d)*scale T/8)) :
    ∃ p g a, Feed d δ T t p g a := by
  have hs := positive ht.1
  have he := increases ht.2
  have hp := hs.trans_le he
  have hj := Rectangle.small hd
  have hn : 0 < (1+beta d)*scale T := mul_pos (by linarith only [hj.1]) hp
  obtain ⟨g,hg,hR⟩ := parameter hd ht.1 (he.trans (by linarith only [hy]))
  obtain ⟨a,ha,hb⟩ := wall_input (sub_nonneg.mpr ht.2)
    ((increases (sub_le_self T ht.1.le)).trans (by linarith only [hy])) hj
  let p : Tray := ⟨scale t/scale T,scale T,beta d,δ/((1+beta d)*scale T)⟩
  have h : scale t = p.s := (div_mul_cancel₀ _ hp.ne').symm
  refine ⟨p,g,a,hd,ht,⟨⟨div_pos hs hp,(div_le_one hp).mpr he⟩,⟨hp,hy⟩,hj,
    div_nonneg hw.1 hn.le,(div_le_iff₀ hn).mpr (by linarith only [hw.2])⟩,h,rfl,rfl,?_,hg,ha,?_,hb⟩
  · change δ = scale T*((1+beta d)*(δ/((1+beta d)*scale T)))
    rw [← mul_assoc,mul_comm (scale T),mul_div_cancel₀ _ hn.ne']
  rw [hR]
  unfold Tray.R Tray.u Tray.Z Tray.width Tray.K Tray.n
  rw [← h]
  change Rectangle.poly (beta d) g (scale t) = (1-scale t)^2 -
    beta d * (scale t * ((2-scale t)-scale t *
      (2*(1+beta d)-scale t*(2*(1+beta d)*(1+2*beta d)/3+scale t*g))))
  unfold Rectangle.poly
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

theorem time_cap : t ≤ p.s*(2+p.s+p.s^2)/4 := by
  rw [← v.current]
  exact elapsed v.time.1 (by rw [v.current];exact v.good.s3)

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
  rw [← v.back_eq,← v.slow,back,Rectangle.decay,← Real.exp_add]
  unfold fast beta
  congr 1
  ring

end Feed
#print axioms feed
#print axioms Feed.rapid

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
