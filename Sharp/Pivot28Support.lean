module
public import Sharp.Pivot28Curve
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

namespace Prompt.Pivot
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

variable {F : ℝ → ℝ} {V : ℕ → ℝ → ℝ} {G : ℕ → ℝ} {g K : ℝ}

/-- At a differentiability point, pointwise convergence and a supporting
line with a uniform quadratic loss force convergence of the slopes.
Both the support and the convergence hypotheses are local in x. -/
theorem sloped_limit (hd : HasDerivAt F g 1)
    (hc : ∀ᶠ x in 𝓝 (1:ℝ), Tendsto (fun n => V n x) atTop (𝓝 (F x)))
    (hh : ∀ᶠ x in 𝓝 (1:ℝ), ∀ᶠ n in atTop,
      V n 1 + (x-1)*G n - K*(x-1)^2 ≤ V n x) :
    Tendsto G atTop (𝓝 g) := by
  let B := fun (x : ℝ) => F x + K*(x-1)^2
  have hb : HasDerivAt B g 1 := by
    have ha := hd.add ((((hasDerivAt_id' (1:ℝ)).sub_const 1).pow 2).const_mul K)
    simp at ha
    exact ha
  have hp := hc.self_of_nhds
  have h₀ : ∀ᶠ x in 𝓝 (1:ℝ), Tendsto
      (fun n => (V n x + K*(x-1)^2 - V n 1)/(x-1)) atTop (𝓝 (_root_.slope B 1 x)) := by
    filter_upwards [hc] with x hx
    rw [slope_def_field]
    simpa only [B,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using
      (((hx.add_const (K*(x-1)^2)).sub hp).div_const (x-1))
  obtain ⟨hl,hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hb
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb'
    have hw : ∀ᶠ x in 𝓝[<] (1:ℝ), x < 1 := self_mem_nhdsWithin
    obtain ⟨x,hx,⟨hx₀,hs⟩,hu⟩ := (hw.and
      (((h₀.and hh).filter_mono nhdsWithin_le_nhds).and
        (hl.eventually (lt_mem_nhds hb')))).exists
    have hx' : x < 1 := hx
    filter_upwards [hs,hx₀.eventually (lt_mem_nhds hu)] with n hn he
    exact he.trans_le ((div_le_iff_of_neg (sub_neg.mpr hx')).2 (by linarith only [hn]))
  · intro b hb'
    have hw : ∀ᶠ x in 𝓝[>] (1:ℝ), x > 1 := self_mem_nhdsWithin
    obtain ⟨x,hx,⟨hx₀,hs⟩,hu⟩ := (hw.and
      (((h₀.and hh).filter_mono nhdsWithin_le_nhds).and
        (hr.eventually (gt_mem_nhds hb')))).exists
    have hx' : 1 < x := hx
    filter_upwards [hs,hx₀.eventually (gt_mem_nhds hu)] with n hn he
    exact lt_of_le_of_lt ((le_div_iff₀ (sub_pos.mpr hx')).2 (by linarith only [hn])) he

#print axioms sloped_limit

end Prompt.Pivot

end Dual

end
end Landau.Sharp
