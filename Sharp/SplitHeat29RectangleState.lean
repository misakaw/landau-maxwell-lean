module
public import Sharp.SplitHeat29RectangleThermal
public import Sharp.SplitHeat29RectangleInformation
public import Sharp.Pack29Shape
public import Sharp.Pack29Incidence
public import Sharp.Pack29Hot
public import Sharp.Pack29Cold
public import Sharp.Pack29End
public import Sharp.Pack29Prices
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Rectangle
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.Axial
variable {T x y z j u U w P B K D M R₀ : ℝ}

variable {p : Box}

structure State (d : ℕ) (T t : ℝ) (p : Box) : Prop where
  dim : 4 ≤ d
  time : t ∈ Ioc 0 T
  good : p.Good
  current : scale t = p.s
  last : scale T = p.y
  rank : beta d = p.j
  temp : thermalFactor d t = p.R

theorem state (hd : 4 ≤ d) (ht : t ∈ Ioc 0 T) (hy : scale T ≤ 1/3) :
    ∃ p, State d T t p := by
  have hs := positive ht.1
  have he := increases ht.2
  have hp := hs.trans_le he
  obtain ⟨w,hw,hR⟩ := parameter hd ht.1 (he.trans hy)
  let p : Box := ⟨scale t/scale T, scale T, beta d, w⟩
  have h : scale t = p.s := (div_mul_cancel₀ _ hp.ne').symm
  have hr : thermalFactor d t = p.R := by
    rw [p.thermal,← h]
    exact hR
  refine ⟨p,hd,ht,⟨?_,⟨hp,hy⟩,small hd,hw,?_⟩,h,rfl,rfl,hr⟩
  · exact ⟨div_pos hs hp,(div_le_one hp).mpr he⟩
  rw [← hr]
  exact thermalFactor_pos _ _

namespace State
variable (v : State d T t p)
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
  rw [Box.u,← v.current,scale,sub_sub_cancel]

theorem final_unit : Real.exp (-2*T) = p.U := by
  rw [Box.U,← v.last,scale,sub_sub_cancel]

theorem clock_c : Orbit.clock.c t = p.c := by
  change Real.exp (2*t) = 1/p.u
  rw [← v.unit,neg_mul,Real.exp_neg,one_div,inv_inv]

theorem clock_u : Orbit.clock.u t = p.X := by
  change (Orbit.clock.c t-1)/2 = _
  rw [v.clock_c,Box.c,Box.X]
  have hu := v.good.u_pos
  field_simp
  unfold Box.u
  ring

theorem e : E d t = p.s*p.D := by
  rw [E,v.temp,Box.R,sub_sub_cancel]

theorem m : BeamModel.M d t = p.M := by
  rw [BeamModel.M,div_eq_inv_mul,← one_div,v.temp]
  change 1+beta d*p.R=_
  rw [v.rank]
  rfl

theorem g_eq : g d t = 2*p.n*p.R := by
  change 2*(1+beta d)*thermalFactor d t=_
  rw [v.rank,v.temp]
  rfl

theorem cap : Line.cap d t = p.s^2*p.K := by
  rw [Line.cap,Axial.cap,unit_eq,← order_eq,v.temp,v.unit,v.d_eq,v.q]
  exact Box.variance v.good

end State
#print axioms state
#print axioms State.cap

end Rectangle

end SplitHeat
end Dual
end
end Landau.Sharp
