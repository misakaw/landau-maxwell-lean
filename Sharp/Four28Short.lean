module
public import Sharp.Four28Test
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Four
open Delta Delta.Axes Line
variable {k : Fin 4} {T : ℝ}

def Width (t : ℝ) : Prop :=
  heatF t ≤ 38/5*t^3 ∧ heatG t ≤ 48/5*t^2 ∧
    8/125 ≤ heatU t*t^2 ∧ 0 < heatV t ∧ t*heatV t ≤ 13/50 ∧ 3*t ≤ heatL t

def dP (t : ℝ) := 356/25*t^3
def dQ (t : ℝ) := 243/25*t^2

theorem poly_rate (ht : 0 < t) (hb : t ≤ 1/10) (h : Width t) :
    heatRhsP (heatPBar t) (heatQBar t) (heatF t) ≤ dP t ∧
      heatRhsQ (heatPBar t) (heatQBar t) (heatG t) ≤ dQ t := by
  unfold heatRhsP heatRhsQ heatPBar heatQBar dP dQ
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hb 2) (sq_nonneg t)
  constructor
  · linarith only [h.1,pow_pos ht 3,pow_pos ht 4]
  linarith only [h.2.1,hh,sq_nonneg t,pow_pos ht 3]

theorem poly_barrier (hb : T ≤ 1/10) (hw : ∀ s ∈ Ioc 0 T, Width s) :
    Barrier 4 clock gauge T heatPBar heatQBar dP dQ := by
  refine barrier T ?_ ?_ (fun s _ => ⟨heatPBar_deriv s,heatQBar_deriv s⟩)
    (fun s hs => poly_rate hs.1 (hs.2.trans hb) (hw _ hs))
  · norm_num [heatPBar,heatQBar]
  exact ⟨fun s _ => (heatPBar_deriv s).continuousAt.continuousWithinAt,
    fun s _ => (heatQBar_deriv s).continuousAt.continuousWithinAt⟩

theorem poly_margin (ht : 0 < t) (hw : Width t) :
    0 < heatMargin 3 heatL heatPBar heatQBar heatU heatV heatH t := by
  obtain ⟨_,_,hu,hv,hw',hl⟩ := hw
  exact heatLocalMargin_positive ht (heatPBar t) (heatQBar t)
    (by unfold heatPBar;positivity) (by unfold heatQBar;positivity)
    le_rfl le_rfl hu hv hw' hl

theorem early (h : ∀ᶠ t in 𝓝[>] (0:ℝ), Width t) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (ξ : Curve 4), MomentFlow ξ →
      ∀ k, AxialData (ξ 0) k → ScaledD ξ t ≤ 5 := by
  obtain ⟨u,hu,hw⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  apply mem_nhdsGT_iff_exists_Ioc_subset.mpr
  refine ⟨min u (1/10),lt_min hu (by norm_num),?_⟩
  intro t ht ξ hv k hk
  have hf (s : ℝ) (hs : s ∈ Ioc 0 t) : Width s :=
    hw (show s ∈ Ioc 0 u from ⟨hs.1,hs.2.trans (le_min_iff.mp ht.2).1⟩)
  have hb := (le_min_iff.mp ht.2).2
  exact line_cap hv hk ht.1 (hb.trans (by norm_num)) (poly_barrier hb hf)
    (poly_margin ht.1 (hf _ ⟨ht.1,le_rfl⟩)).le

#print axioms poly_margin
#print axioms early

end Four

end Dual

end
end Landau.Sharp
