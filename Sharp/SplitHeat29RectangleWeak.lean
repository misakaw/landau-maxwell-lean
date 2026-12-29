module
public import Sharp.SplitHeat29RectangleTrial
public import Sharp.SplitHeat29RectangleFlow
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

theorem one_fifth (ht : t ≤ 1/5) : scale t ≤ 1/3 := by
  have h : (39:ℝ)/40 ≤ Real.exp (-(1/40)) := by
    linarith only [Real.add_one_le_exp (-(1/40))]
  have he : Real.exp (-(1/40))^16 = Real.exp (-2*(1/5)) := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have hs := pow_le_pow_left₀ (by norm_num) h 16
  rw [he] at hs
  apply (increases ht).trans
  unfold scale
  norm_num at hs
  linarith only [hs]

theorem axes_bound {k : Fin d} (hd : 4 ≤ d)
    (hv : MomentFlow ν) (hk : AxialData (ν 0) k) (ht : 0 < t)
    (hy : scale t ≤ 1/3) :
    ScaledD ν t + scale t/25 ≤ (d:ℝ)+1 := by
  have hd' := hv.dim
  let : NeZero d := ⟨by omega⟩
  obtain ⟨E,_,_,_⟩ := universal_realization hd'
  rw [← le_sub_iff_add_le]
  by_contra! hx
  have hp : 0 ≤ (d:ℝ)+1-scale t/25 := by linarith only [hy,Nat.cast_nonneg (α:=ℝ) d]
  obtain ⟨ρ,hρ,hfew,hdiag,hu⟩ := atomic_violation E hd' hv ht hp hx
  have : IsProbabilityMeasure ρ := hρ.prob
  obtain ⟨_,_,B,hC⟩ := FewAtoms.cloud hfew hρ.prob
  have hc : AxialData B.start k := by
    rw [AxialData,hC,hdiag]
    exact hk
  obtain ⟨hν,he⟩ := E.velocity_solution hρ hd'
  have hh := cloud_balance (sufficient hd ht hy) hν (he.trans hC.symm) hc ht
  exact hu.not_ge (hh.trans (le_sub_iff_add_le.mpr (terminal hd ht hy)))

/-- Explicit quantitative bound for every line law in dimension at least
four on the closed interval up to 1/5 (with t strictly positive). -/
theorem line (hd : 4 ≤ d) {y : Space d} (hv : Weak ν) (hn : Normalized (ν 0))
    (hy : r2 y = 1) (hz : Thin.transverse (ν 0) y = 0) (ht : t ∈ Ioc (0:ℝ) (1/5)) :
    ScaledD ν t + scale t/25 ≤ (d:ℝ)+1 := by
  obtain ⟨ξ,k,hm,ha,he⟩ := axial_of_line hv hn hy hz
  rw [← he t ht.1]
  exact axes_bound hd hm ha ht.1 (one_fifth ht.2)

#print axioms one_fifth
#print axioms axes_bound
#print axioms line

end Rectangle

end SplitHeat
end Dual
end
end Landau.Sharp
