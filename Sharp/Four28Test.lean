module
public import Sharp.Four28Width
public import Sharp.Four28Time
public import Sharp.Line28Actual
public import Sharp.Line28Limit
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

variable {P Q P' Q' : ℝ → ℝ}

theorem test (ht : 0 < T) (hT : T ≤ 1)
    (hm : 0 ≤ heatMargin 3 heatL P Q heatU heatV heatH T) :
    Line.Test 4 clock gauge T P Q (heatWeight (P T) (heatU T) (heatH T))
      (heatWeight (Q T) (heatV T) (heatH T)) := by
  have hw : 2*heatH T ≤ heatWeight (P T) (heatU T) (heatH T) := le_max_left _ _
  have hz : 2*heatH T ≤ heatWeight (Q T) (heatV T) (heatH T) := le_max_left _ _
  have hp := mul_pos (by norm_num : (0:ℝ) < 2) (gauge_pos ht)
  have hd : 2 ≤ 4 := by decide
  refine ⟨clock_valid hT,by norm_num [gauge,heatH],fun s _ => gauge_diff s,rfl,
    ⟨1,top_limit hd clock_first gauge_second⟩,⟨1/2,low_limit hd clock_first gauge_first⟩,
    ⟨hp.trans_le hw,hp.trans_le hz⟩,⟨hw,hz⟩,?_⟩
  simp only [clock,gauge,q,u_eq,v_eq,credit_eq]
  unfold heatMargin at hm
  change Delta.Axes.heatCost (P T) (heatU T) (heatH T) +
    3*Delta.Axes.heatCost (Q T) (heatV T) (heatH T) ≤ heatL T
  linarith only [hm]

theorem barrier (T : ℝ)
    (h₀ : 0 ≤ P 0 ∧ 0 ≤ Q 0)
    (hc : ContinuousOn P (Icc 0 T) ∧ ContinuousOn Q (Icc 0 T))
    (hd : ∀ s ∈ Ioc 0 T, HasDerivAt P (P' s) s ∧ HasDerivAt Q (Q' s) s)
    (hu : ∀ s ∈ Ioc 0 T, heatRhsP (P s) (Q s) (heatF s) ≤ P' s ∧
      heatRhsQ (P s) (Q s) (heatG s) ≤ Q' s) :
    Barrier 4 clock gauge T P Q P' Q' := by
  refine ⟨h₀,hc,hd,fun s hs => ?_⟩
  simp only [clock,gauge,f_eq,g_eq,q]
  refine ⟨(hu s hs).1,?_⟩
  have h := (hu s hs).2
  unfold heatRhsQ at h
  unfold Axial.n
  linarith only [h]

theorem line_cap {ξ : Curve 4} (hv : MomentFlow ξ) (hk : AxialData (ξ 0) k)
    (ht : 0 < T) (hT : T ≤ 1)
    (hb : Barrier 4 clock gauge T P Q P' Q')
    (hm : 0 ≤ heatMargin 3 heatL P Q heatU heatV heatH T) :
    ScaledD ξ T ≤ 5 := by
  have hh := (test ht hT hm).bound hb hv hk ht
  norm_num at hh
  exact hh

#print axioms test
#print axioms line_cap

end Four

end Dual

end
end Landau.Sharp
