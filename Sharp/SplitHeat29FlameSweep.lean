module
public import Sharp.SplitHeat29FlameAlpha
public import Sharp.SplitHeat29FlameGamma
public import Sharp.Pack29FlameCert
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
namespace Good
variable (hp : p.Good)
include hp

theorem enough (hg : g ∈ Icc (1/10:ℝ) (1/4)) (ha : a ∈ Icc (2:ℝ) 3) :
    p.Enough g a := by
  have hx := Ioc_subset_Icc_self hp.hx
  have hj := Ioc_subset_Icc_self hp.hj
  have h₁ : (1/10:ℝ) ∈ Icc (1/10) (1/4) := by norm_num
  have h₂ : (1/4:ℝ) ∈ Icc (1/10) (1/4) := by norm_num
  have k₁ : (2:ℝ) ∈ Icc 2 3 := by norm_num
  have k₂ : (3:ℝ) ∈ Icc 2 3 := by norm_num
  refine (along_g p a).sweep hp (by norm_num) ?_ ?_ (fun _ h => h) (fun _ _ => ha) hg
  · exact (along_a p (1/10)).sweep hp (by norm_num)
      (hp.corner h₁ k₁ (cert_first hx (Ioc_subset_Icc_self hp.hy) hj hp.hw))
      (hp.corner h₁ k₂ (cert_second hx (Ioc_subset_Icc_self hp.hy) hj hp.hw))
      (fun _ _ => h₁) (fun _ h => h) ha
  · exact (along_a p (1/4)).sweep hp (by norm_num)
      (hp.corner h₂ k₁ (cert_third hx (Ioc_subset_Icc_self hp.hy) hj hp.hw))
      (hp.corner h₂ k₂ (cert_fourth hx (Ioc_subset_Icc_self hp.hy) hj hp.hw))
      (fun _ _ => h₂) (fun _ h => h) ha

#print axioms enough

end Good
end Tray

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
