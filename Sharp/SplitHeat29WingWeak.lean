module
public import Sharp.SplitHeat29WingCloud
public import Sharp.RampEarly
public import Sharp.SplitHeat29RectangleWeak
public import Sharp.ThinLine28
public import Sharp.ThinConcentration28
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
variable {i k : Fin d}

theorem flow (hd : 4 ≤ d) (hv : MomentFlow ν) (ht : 0 < t)
    (hy : scale t ≤ 1/10)
    (hk : MinDiffusion (ν 0) (diffusivity (ν 0) k))
    (ha : (d:ℝ)*scale t*(1-10*scale t) ≤ 8*(order d*diffusivity (ν 0) k)) : ScaledD ν t ≤ (d:ℝ)+1 := by
  let : NeZero d := ⟨by omega⟩
  have hd' := hv.dim
  have hq := order_pos hd'
  have hn : (d:ℝ)/order d = 1+beta d := by unfold beta; field_simp; unfold order; ring
  have hh (i) : Velocity.diagonal (ν 0) i ≤ Velocity.diagonal (ν 0) k := by
    have h := (div_le_div_iff_of_pos_right hq).mp (hk.2.2 i)
    linarith only [h]
  by_cases hw : diffusivity (ν 0) k ≤ (1+beta d)*scale t
  · obtain ⟨E,_,_,_⟩ := universal_realization hd'
    by_contra! hx
    obtain ⟨ρ,hρ,hfew,hdiag,hu⟩ := atomic_violation E hd' hv ht (by positivity) hx
    have : IsProbabilityMeasure ρ := hρ.prob
    obtain ⟨_,_,B,hC⟩ := FewAtoms.cloud hfew hρ.prob
    have hmax (i) : Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k := by
      rw [hC,hdiag,hdiag]
      exact hh i
    have hδ : diffusivity B.start k ≤ (1+beta d)*scale t := by
      rw [hC,diffusivity,hdiag]
      exact hw
    have hb : 1 ≤ 8*(diffusivity B.start k/((1+beta d)*scale t))+10*scale t := by
      rw [show diffusivity B.start k = diffusivity (ν 0) k by rw [hC,diffusivity,hdiag];rfl,
        ← hn,← sub_le_iff_le_add,← mul_div_assoc]
      have hp := positive ht
      have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      field_simp
      linarith only [ha]
    obtain ⟨hν,he⟩ := E.velocity_solution hρ hd'
    exact hu.not_ge (cloud_bound hd hν (he.trans hC.symm) hmax ht hy hδ hb)
  apply ramp_early hv ht
  intro i
  rw [rampWidth,hn]
  exact (le_of_not_ge hw).trans (div_le_div_of_nonneg_right (sub_le_sub_left (hh i) _) hq.le)

theorem weak_bound (hd : 4 ≤ d) (hw : Weak ν) (hn : Normalized (ν 0)) (ht : 0 < t)
    (hy : scale t ≤ 1/10) (ha : ∀ w : Space d, r2 w = 1 →
      (d:ℝ)*scale t*(1-10*scale t) ≤ 8*Thin.transverse (ν 0) w) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  obtain ⟨ξ,i,w,hv,hm,hw',he,hx⟩ := Thin.axes hw.dim hw hn
  rw [← hx t ht]
  exact flow hd hv ht hy hm (by rw [← he];exact ha w hw')

#print axioms flow
#print axioms weak_bound

end Wing

end SplitHeat
end Dual
end
end Landau.Sharp
