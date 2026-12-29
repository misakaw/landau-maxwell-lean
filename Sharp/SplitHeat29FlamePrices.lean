module
public import Sharp.SplitHeat29FlameFeed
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

theorem price_base : Band.ratio T δ = p.B0 := by
  rw [Band.ratio,v.last,v.width,Tray.D,mul_div_cancel_left₀ _ v.good.y0.ne']
  rfl

theorem last_high : Band.high T δ = p.U/(p.y^2*p.B0) := by
  rw [Band.high,v.price_base,v.last]
  rfl

theorem last_low : wc T = p.U/p.y^2 := by
  rw [wc,v.last]
  rfl

theorem prices :
    R d (Band.high T δ) (wc T) T t = p.norm*p.r a ∧
    L d (Band.high T δ) (wc T) T t = p.norm*p.l a := by
  unfold R L BeamModel.weight
  rw [v.q,v.d_eq,v.slow,v.rapid,v.last_high,v.last_low]
  exact v.good.adjoint a

theorem common : Band.major d T δ t = p.norm*p.P a := by
  rw [Band.major,v.prices.1,v.rapid,v.last_high,v.price_base,Tray.P,mul_add]
  congr 1
  have hu := v.good.u0
  have hy := v.good.y0
  have hb := v.good.B0pos
  unfold Tray.norm
  field_simp

theorem majorizes :
    R d (Band.high T δ) (wc T) T t ≤ Band.major d T δ t ∧
    L d (Band.high T δ) (wc T) T t ≤ Band.major d T δ t := by
  rw [v.prices.1,v.prices.2,v.common]
  exact ⟨mul_le_mul_of_nonneg_left (v.good.top v.price).1 v.good.norm_pos.le,
    mul_le_mul_of_nonneg_left (v.good.top v.price).2 v.good.norm_pos.le⟩

end Feed
#print axioms Feed.prices
#print axioms Feed.majorizes

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
