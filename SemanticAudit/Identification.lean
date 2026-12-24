module

public import SemanticAudit.Difference
public import SemanticAudit.ClassicalData
public import SemanticAudit.Blowup
public import SemanticAudit.FiniteCost

@[expose] public section

/-! Closed and classical dissipation agree at every admissible classical input, including infinity. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Landau Landau.Velocity

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

variable {p : V d → V d}

/-- Pointwise differentiability and a distributional gradient force agreement a.e.
There is no assumption on the integrability of the pointwise derivative. -/
theorem derivative_ae {u : V d → ℝ} (hu : Differentiable ℝ u) (hg : WeakGradient u g)
    (i : Fin d) : ∀ᵐ x ∂volume, g x i = derivAt i u x := by
  let b : ContDiffBump (0 : V d) := ⟨1,2,by norm_num,by norm_num⟩
  let φ := b.normed volume
  have hφ : ContDiff ℝ ∞ φ := b.contDiff_normed
  have hk : HasCompactSupport φ := b.hasCompactSupport_normed
  have h1 : (∫ y, φ y) = 1 := b.integral_normed
  filter_upwards [local_average_limit (hg.locally i) φ hφ.continuous hk h1] with x hx
  have he : g x i = D i u x :=
    tendsto_nhds_unique hx (ArticleFlow.weak_limit hg hu x i hφ hk h1)
  rw [partial_eq]
  exact he

theorem ClassicalScore.finite_closed (hd : 2 ≤ d) (hh : Admissible h)
    (hc : ClassicalScore h p) (hf : Dcl h ≠ ⊤) : classicalD h p = Dcl h := by
  have hF : closedF h ≠ ⊤ := by
    rw [← F_eq_closed hh, no_truncation hd hh]
    exact ENNReal.add_ne_top.mpr ⟨hf, ENNReal.ofReal_ne_top⟩
  obtain ⟨G,hG,_⟩ := exists_finite_gradient hF
  have hG' : WeakGradient (sqrtDensity h) (rootField h p) := by
    refine hG.congr (EventuallyEq.refl _ _) fun i => ?_
    have hi := derivative_ae hc.root_diff hG i
    rw [hc.root_deriv] at hi
    exact hi
  have he := (hc.density hh).collision_eq hd (admissible_second hh) hF hG'
  rw [hc.score_eq] at he
  rw [classicalD_eq, collisionD_eq hh hc.measurable, he, Dcl_eq_closed hh]

/-- No finiteness assumption on either side, even at the initial time. -/
theorem ClassicalScore.equality (hd : 2 ≤ d) (hh : Admissible h)
    (hc : ClassicalScore h p) : classicalD h p = Dcl h := by
  by_cases hf : Dcl h ≠ ⊤
  · exact ClassicalScore.finite_closed hd hh hc hf
  push Not at hf
  rw [hf]
  by_contra hfin
  obtain ⟨hg,hmem⟩ := ClassicalScore.differential_control hd hh hc hfin
  let _ := (hc.density hh).finite
  have hcost := ArticleFlow.finite_cost hd (admissible_second hh) hmem
  have hF : closedF h ≠ ⊤ := by
    rw [hg.closedF_eq]
    exact ENNReal.mul_ne_top (by norm_num) hcost
  rw [← F_eq_closed hh, no_truncation hd hh, hf, top_add] at hF
  exact hF rfl

theorem Represents.value (hd : 2 ≤ d) (hk : Admissible k)
    (hr : Represents h p k) : classicalD h p = Dcl k := by
  have hh := hk.congr hr.1.symm
  exact (ClassicalScore.equality hd hh hr.2).trans (Dcl_congr hh hk hr.1)

/-- Comparison of any two classical choices, with s=0 permitted when defined. -/
theorem Weak.classical_two_times (hw : Weak f f₀) (hd : 2 ≤ d)
    (hs : 0 ≤ s) (hst : s ≤ t) {q : V d → V d}
    (hr : Represents h p (f s)) (hr' : Represents k q (f t)) :
    classicalD k q ≤ classicalD h p * ENNReal.ofReal (Real.exp (-2 * mass f₀ * (t - s))) := by
  rw [Represents.value hd (hw.slices _ (hs.trans hst)) hr',
    Represents.value hd (hw.slices _ hs) hr]
  exact all_masses _ hd _ _ hw _ _ hs hst

end
end Article
