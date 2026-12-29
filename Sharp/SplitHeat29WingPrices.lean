module
public import Sharp.SplitHeat29WingTransfer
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
open Rectangle
variable {t T δ a g : ℝ} {p : Tray}

def ratio (d : ℕ) (T δ : ℝ) := ((1+beta d)+4*(δ/scale T))/3 + 2*scale T*(1-scale T)
def high (d : ℕ) (T δ : ℝ) := (1-scale T)/((scale T)^2*ratio d T δ)
def major (d : ℕ) (T δ t : ℝ) := R d (high d T δ) (wc T) T t +
  Real.exp (fast d*(t-T))*high d T δ*(2*ratio d T δ-1)^2/8

def Tray.norm (p : Tray) := p.U^2/(p.u^3*p.y^2*p.B0)

namespace Tray.Good
variable (hp : p.Good)
include hp

theorem norm_pos : 0 < p.norm :=
  div_pos (pow_pos hp.U0 _)
    (mul_pos (mul_pos (pow_pos hp.u0 _) (pow_pos hp.y0 _)) hp.B0pos)

theorem adjoint (a : ℝ) :
    let w := p.U/(p.y^2*p.B0)
    let z := p.U/p.y^2
    let m := (w+1/p.j*z)/(1+1/p.j)
    let F := p.U/p.u*(1-p.n*p.J a/p.u^2)
    m*(p.U/p.u)+(w-m)*F = p.norm*p.r a ∧
      m*(p.U/p.u)+(z-m)*F = p.norm*p.l a := by
  have hu := hp.u0
  have hy := hp.y0
  have hj := hp.hj.1
  have hb := hp.B0pos
  have hn : 0 < p.j+1 := by positivity
  dsimp only
  unfold norm r l e n
  constructor <;> field_simp <;> ring

end Tray.Good
namespace Feed
variable (v : Feed d δ T t p g a)
include v

theorem price_base : ratio d T δ = p.B0 := by
  rw [ratio,v.rank,v.last,v.width,Tray.D,mul_div_cancel_left₀ _ v.good.y0.ne']
  rfl

theorem last_high : high d T δ = p.U/(p.y^2*p.B0) := by
  rw [high,v.price_base,v.last]
  rfl

theorem last_low : wc T = p.U/p.y^2 := by
  rw [wc,v.last]
  rfl

theorem prices :
    R d (high d T δ) (wc T) T t = p.norm*p.r a ∧
    L d (high d T δ) (wc T) T t = p.norm*p.l a := by
  unfold R L BeamModel.weight
  rw [v.q,v.d_eq,v.slow,v.rapid,v.last_high,v.last_low]
  exact v.good.adjoint a

theorem common : major d T δ t = p.norm*p.P a := by
  rw [major,v.prices.1,v.rapid,v.last_high,v.price_base,Tray.P,mul_add]
  congr 1
  have hu := v.good.u0
  have hy := v.good.y0
  have hb := v.good.B0pos
  unfold Tray.norm
  field_simp

theorem majorizes :
    R d (high d T δ) (wc T) T t ≤ major d T δ t ∧
    L d (high d T δ) (wc T) T t ≤ major d T δ t := by
  rw [v.prices.1,v.prices.2,v.common]
  exact ⟨mul_le_mul_of_nonneg_left (v.good.top v.price).1 v.good.norm_pos.le,
    mul_le_mul_of_nonneg_left (v.good.top v.price).2 v.good.norm_pos.le⟩

end Feed
#print axioms Feed.prices
#print axioms Feed.majorizes

end Wing

end SplitHeat
end Dual
end
end Landau.Sharp
