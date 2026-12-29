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
namespace Tray
variable {p : Tray} {g a : ℝ}

theorem fraction {h M N l : ℝ} (hh : 0 < h) (hM : 0 < M)
    (hN : 0 < N) (hl : 0 < l) (r H i X Y Q U u Z : ℝ)
    (hval : 0 ≤ 2*u^6*h*M*N*l*Z-U^2*(M*N*l*(r*H^2+h*Q)+
      h*(i*N*X^2+M*Y^2))) :
    U^2*(r*H^2/h+Q+i*(X^2/(M*l))+Y^2/(N*l)) ≤ 2*u^6*Z := by
  field_simp
  linarith only [hval]

namespace Good
variable (hp : p.Good)
include hp

theorem corner (hg : g ∈ Icc (1/10:ℝ) (1/4)) (ha : a ∈ Icc (2:ℝ) 3)
    (ht : 0 ≤ Digits.Vector.CoreFlame.value p.x p.y p.j p.w g a) :
    p.Enough g a := by
  obtain ⟨hh,hM,hN⟩ := hp.denom hg
  exact fraction hh hM hN (hp.prices ha).2 (p.r a) (p.H g) (p.j*(1-p.j))
    (p.first g a) (p.second g a) (p.small g a) p.U p.u _ ht

theorem representation (hg : g ∈ Icc (1/10:ℝ) (1/4)) (ha : a ∈ Icc (2:ℝ) 3) :
    p.total g a = (p.r a*p.H g)^2/(p.r a*p.h g) +
      p.small g a + p.j*(1-p.j)*(p.first g a^2/(p.M g*p.l a)) +
        p.second g a^2/(p.N g*p.l a) := by
  have hr := (hp.prices ha).1
  have hh := (hp.denom hg).1
  have : p.r a*p.H g^2/p.h g = (p.r a*p.H g)^2/(p.r a*p.h g) := by
    field_simp
  unfold total
  rw [this]
end Good
end Tray

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
