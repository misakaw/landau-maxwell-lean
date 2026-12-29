module
public import Sharp.SplitHeat29RectangleThermal
public import Sharp.Pack29WingEval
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

namespace Wing
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreWing
/-- Dimensionless running fraction, terminal scale, reciprocal order
and transverse energy divided by the critical transverse scale. -/
structure Tray where
  x : ℝ
  y : ℝ
  j : ℝ
  w : ℝ

namespace Tray
variable (p : Tray)

structure Good : Prop where
  hx : p.x ∈ Ioc (0:ℝ) 1
  hy : p.y ∈ Ioc (0:ℝ) (1/10)
  hj : p.j ∈ Ioc (0:ℝ) (1/3)
  hw : p.w ∈ Icc (0:ℝ) 1
  away : 1 ≤ 8*p.w+10*p.y

def s : ℝ := p.x*p.y
def n : ℝ := 1+p.j
def u : ℝ := 1-p.s
def U : ℝ := 1-p.y
def width : ℝ := 2-p.s
def A : ℝ := p.n*p.w
def D : ℝ := p.y*p.A
def B0 : ℝ := (p.n+4*p.A)/3+2*p.y*p.U
def K (g : ℝ) : ℝ := 2*p.n-p.s*(2*p.n*(1+2*p.j)/3+p.s*g)
def Z (g : ℝ) : ℝ := p.s*(p.width-p.s*(p.K g))
def R (g : ℝ) : ℝ := p.u^2-p.j*(p.Z g)
def m (g : ℝ) : ℝ := (1-p.D)*(p.R g)
def h (g : ℝ) : ℝ := 1-(p.m g)
def M (g : ℝ) : ℝ := 1+p.j*(p.R g)
def N (g : ℝ) : ℝ := 1+(p.j-p.D)*(p.R g)
def J (a : ℝ) : ℝ := (p.y-p.s)*(p.u-p.j*(p.y-p.s)*a/4)
def e (a : ℝ) : ℝ := (p.J a)*(1-p.B0)
def r (a : ℝ) : ℝ := p.u^2-(p.e a)
def l (a : ℝ) : ℝ := p.u^2*p.B0+p.j*(p.e a)
def P (a : ℝ) : ℝ := (p.r a)+(p.u^2-p.n*(p.J a))*(2*p.B0-1)^2/8
def L : ℝ := 2*p.u-p.U
def B : ℝ := p.U*(1-2*p.n*p.s)
def C : ℝ := p.B-p.L
def b : ℝ := 2*p.u*p.y-p.s*p.U
def v : ℝ := 2*p.u*p.U*p.s*(2*p.y-p.s)+(4*p.D+p.n*p.s)*p.U/3-p.b
def E (a : ℝ) : ℝ := p.s*p.v*(2*(p.r a)-(p.l a))
def H (g : ℝ) : ℝ := p.U-p.B*(p.m g)+2*p.s*p.u^2*p.U*(4*p.y-3*p.s)+(4*p.D+p.n*p.s*(1+p.u))*p.U/3+p.s*p.b
def hr (g : ℝ) : ℝ := (-8*p.s*(p.D*p.u^2+p.n*(1-p.D)*(p.Z g))*p.U^2+4*p.s*p.n*(p.m g)*p.U^2+
        4*p.s^2*p.D*p.u^2*p.U^2-2*p.s*p.b*p.U+p.U^2*(p.h g)+4*p.s*p.v^2)
def cr (g : ℝ) : ℝ := (-4*p.s*(1-p.D)*((3+p.j)*p.u^2-p.n*(1+p.n)*(p.Z g))*p.U^2+
        4*p.s^2*(1-p.D)*p.u^2*p.U^2+2*p.s*p.v*p.U+p.U^2*(1-p.D*p.u^2-(1-p.D)*(p.Z g)))
def base : ℝ := p.L^2+p.u^2*p.U^2*(1-8*p.s+4*p.s^2)-2*p.s*p.b*p.U
def tax (a : ℝ) : ℝ := p.U^2*(1-p.j)*p.D*(p.P a)*p.s*(2+p.s+p.s^2)*(2+p.y*p.w)
def small (g a : ℝ) : ℝ := ((p.l a)*(2*p.L*p.B-p.L^2)*(p.m g)+2*p.L*(p.E a)+(p.r a)*(p.hr g)+(p.l a)*(p.cr g)+(p.e a)*p.base+(p.tax a))

def first (g a : ℝ) := p.C*p.R g*p.l a+p.E a

def second (g a : ℝ) := p.C*(p.j-p.D)*p.R g*p.l a+p.j*p.E a

def total (g a : ℝ) :=
  p.r a*(p.H g)^2/p.h g + p.small g a +
    p.j*(1-p.j)*((p.first g a)^2/(p.M g*p.l a)) +
      (p.second g a)^2/(p.N g*p.l a)

def Enough (g a : ℝ) : Prop :=
  p.U^2*p.total g a ≤ 2*p.u^6*charge p.x p.y p.j p.w

end Tray

namespace Tray
variable {p : Tray} {g a : ℝ}
namespace Good
variable (hp : p.Good)
include hp

theorem y0 : 0 < p.y := hp.hy.1
theorem U0 : 0 < p.U := by unfold U; linarith only [hp.hy.2]
theorem s0 : 0 < p.s := mul_pos hp.hx.1 hp.y0
theorem sy : p.s ≤ p.y := mul_le_of_le_one_left hp.y0.le hp.hx.2
theorem s3 : p.s ≤ 1/3 := hp.sy.trans (by linarith only [hp.hy.2])
theorem u0 : 0 < p.u := by unfold u; linarith only [hp.s3]
theorem u3 : 2/3 ≤ p.u := by unfold u; linarith only [hp.s3]
theorem n0 : 0 < p.n := by unfold n; linarith only [hp.hj.1]
theorem n3 : p.n ≤ 4/3 := by unfold n; linarith only [hp.hj.2]
theorem A0 : 0 ≤ p.A := mul_nonneg hp.n0.le hp.hw.1
theorem D0 : 0 ≤ p.D := mul_nonneg hp.y0.le hp.A0
theorem D1 : p.D ≤ 4/9 := by
  have ha : p.A ≤ p.n := mul_le_of_le_one_right hp.n0.le hp.hw.2
  have := mul_le_mul hp.hy.2 (ha.trans hp.n3) hp.A0 (by norm_num)
  unfold D
  linarith only [this]

theorem B0pos : 0 < p.B0 :=
  add_pos_of_nonneg_of_pos (by have := hp.n0; have := hp.A0; positivity) (mul_pos (mul_pos (by norm_num) hp.y0) hp.U0)

theorem Kbound (hg : g ∈ Icc (1/10:ℝ) (1/4)) :
    1 ≤ p.K g ∧ p.K g ≤ 8/3 := by
  have he : 2*p.n*(1+2*p.j) ≤ (8/3)*(5/3) :=
    mul_le_mul (by linarith only [hp.n3]) (by linarith only [hp.hj.2])
      (by linarith only [hp.hj.1]) (by norm_num)
  have hg' := mul_le_mul hp.s3 hg.2 (by linarith only [hg.1]) (by norm_num)
  have hl : 0 ≤ 2*p.n*(1+2*p.j)/3+p.s*g := by
    have := hp.n0
    have := hp.hj.1
    have := hp.s0
    have : 0 < g := by linarith only [hg.1]
    positivity
  have hu := mul_le_mul hp.s3 (show 2*p.n*(1+2*p.j)/3+p.s*g ≤ 2 by
    linarith only [he,hg']) hl (by norm_num)
  unfold K
  have h1 : 1 ≤ p.n := le_add_of_nonneg_right hp.hj.1.le
  constructor
  · linarith only [hu,h1]
  · linarith only [hp.n3,mul_nonneg hp.s0.le hl]

theorem Zbound (hg : g ∈ Icc (1/10:ℝ) (1/4)) :
    0 < p.Z g ∧ p.Z g ≤ 2/3 := by
  have hK : 0 ≤ p.K g := zero_le_one.trans (hp.Kbound hg).1
  have hu := mul_le_mul hp.s3 (hp.Kbound hg).2 hK (by norm_num)
  unfold Z width
  constructor
  · exact mul_pos hp.s0 (by linarith only [hp.s3,hu])
  · exact (mul_le_mul_of_nonneg_left (show 2-p.s-p.s*p.K g ≤ 2 by
      linarith only [hp.s0,mul_nonneg hp.s0.le hK]) hp.s0.le).trans (by linarith only [hp.s3])

theorem Rbound (hg : g ∈ Icc (1/10:ℝ) (1/4)) : 0 < p.R g ∧ p.R g < 1 := by
  have hjz := mul_le_mul hp.hj.2 (hp.Zbound hg).2 (hp.Zbound hg).1.le (by norm_num)
  unfold R
  constructor
  · linarith only [hjz,pow_le_pow_left₀ (by norm_num) hp.u3 2]
  have hu : p.u < 1 := by unfold u; linarith only [hp.s0]
  have := pow_lt_one₀ hp.u0.le hu (by decide : 2 ≠ 0)
  linarith only [this,mul_pos hp.hj.1 (hp.Zbound hg).1]

theorem denom (hg : g ∈ Icc (1/10:ℝ) (1/4)) :
    0 < p.h g ∧ 0 < p.M g ∧ 0 < p.N g := by
  obtain ⟨hr,hr'⟩ := hp.Rbound hg
  have h₀ := mul_nonneg hp.D0 hr.le
  have h₁ := mul_le_of_le_one_right hp.D0 hr'.le
  have hj := mul_pos hp.hj.1 hr
  unfold h m M N
  exact ⟨by linarith only [hr',h₀],by linarith only [hj],by linarith only [hj,h₁,hp.D1]⟩

end Good
end Tray

namespace Tray
variable {p : Tray} {g a : ℝ}
namespace Good
variable (hp : p.Good)
include hp

theorem Jbound (ha : a ∈ Icc (2:ℝ) 3) :
    0 ≤ p.J a ∧ p.n*p.J a < p.u^2 := by
  have hy := sub_nonneg.mpr hp.sy
  have hs : p.y-p.s ≤ 1/3 := by linarith only [hp.hy.2,hp.s0]
  have hm := mul_le_mul hp.hj.2 hs hy (by norm_num)
  have ht := mul_le_mul hm ha.2 (by linarith only [ha.1]) (by norm_num)
  have hl : 0 ≤ p.u-p.j*(p.y-p.s)*a/4 := by linarith only [hp.u3,ht]
  have hu : p.u-p.j*(p.y-p.s)*a/4 ≤ p.u := by
    have := hp.hj.1
    have : 0 < a := by linarith only [ha.1]
    exact sub_le_self _ (by positivity)
  unfold J
  refine ⟨mul_nonneg hy hl,?_⟩
  rw [← mul_assoc,sq]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu (mul_nonneg hp.n0.le hy))
  exact (mul_lt_mul_of_pos_right
    (show p.n*(p.y-p.s) < p.u by
      linarith only [mul_le_mul hp.n3 hs hy (by norm_num),hp.u3]) hp.u0)

theorem prices (ha : a ∈ Icc (2:ℝ) 3) : 0 < p.r a ∧ 0 < p.l a := by
  obtain ⟨hj,hh⟩ := hp.Jbound ha
  have h := mul_nonneg hp.hj.1.le hj
  have hB := hp.B0pos
  unfold n at hh
  unfold r l e
  refine ⟨?_,?_⟩
  · linarith only [hh,h,mul_nonneg hj hB.le]
  have hh' : 0 < p.u^2-p.j*p.J a := by linarith only [hh,hj]
  linarith only [mul_pos hh' hB,h]

theorem top (ha : a ∈ Icc (2:ℝ) 3) : p.r a ≤ p.P a ∧ p.l a ≤ p.P a := by
  have ht := sub_pos.mpr (hp.Jbound ha).2
  have he : p.l a-p.r a = (p.u^2-p.n*p.J a)*(p.B0-1) := by
    unfold l r e n
    ring
  unfold P
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  have h := mul_nonneg ht.le (sq_nonneg (2*p.B0-3))
  linarith only [he,h]

end Good
end Tray

end Wing

end SplitHeat
end Dual
end
end Landau.Sharp
