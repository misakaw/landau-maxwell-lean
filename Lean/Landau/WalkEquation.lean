module

public import Landau.WalkSlope
public import Mathlib.Geometry.Manifold.SmoothApprox

@[expose] public section

/-! Weak time continuity and the integrated test equation, including the initial time. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000


namespace System
variable {d : ℕ} [NeZero d] {S : System d} {μ : Measure (Space d)} [IsProbabilityMeasure μ]
  {H t ε : ℝ} {φ : Space d → ℝ}


theorem Controlled.cont (h : S.Controlled) (hμ : SecondMoments μ) (hh : 0 < H)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ContinuousOn (fun u => pairing (S.curve μ H u) φ) (Ici 0) := by
  intro t ht
  change 0 ≤ t at ht
  refine Metric.continuousWithinAt_iff.mpr (fun ε he => ?_)
  have he' : 0 < ε/3 := by positivity
  obtain ⟨g,hg,hu,hk⟩ := hφ.exists_contDiff_approx ⊤
    (ε := fun _ => ε/3) continuous_const (fun _ => he')
  have hv (u : ℝ) : |pairing (S.curve μ H u) g - pairing (S.curve μ H u) φ| ≤ ε/3 := by
    let _ := S.curve_prob (μ := μ) H u
    exact pairing_diff _ hg.continuous (hc.mono hk) hφ hc (fun x =>
      by simpa only [Real.dist_eq] using (hu x).le)
  obtain ⟨L,hL,hl⟩ := h.curve_lipschitz hμ hh hg (hc.mono hk) (show 0 ≤ t+1 by linarith)
  refine ⟨min 1 (ε/3/L),by positivity,fun u hu' hu => ?_⟩
  rw [Real.dist_eq,lt_min_iff] at hu
  have h₁ := hl t ⟨ht,by linarith⟩ u ⟨hu',by linarith [(abs_lt.mp hu.1).2]⟩
  have h₂ := h₁.trans_lt ((mul_comm _ _).trans_lt ((lt_div_iff₀ hL).mp hu.2))
  rw [Real.dist_eq]
  have h₃ := abs_le.mp (hv u)
  have h₄ := abs_le.mp (hv t)
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp h₂).1],by linarith [(abs_lt.mp h₂).2]⟩

theorem Controlled.op_cont (h : S.Controlled) (hμ : SecondMoments μ) (hh : 0 < H)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ContinuousOn (fun u => pairing (S.curve μ H u) (S.op u φ)) (Ici 0) := by
  intro t ht
  refine Metric.continuousWithinAt_iff.mpr (fun ε he => ?_)
  obtain ⟨δ,hδ,hu⟩ := S.op_modulus (t+1) hφ hc (half_pos he)
  obtain ⟨r,hr,hv⟩ := Metric.continuousWithinAt_iff.mp
    (h.cont hμ hh (S.op_smooth t hφ).continuous (S.op_compact _ hc) t ht) _ (half_pos he)
  refine ⟨min 1 (min r δ),by positivity,fun u hs h' => ?_⟩
  simp only [lt_min_iff] at h'
  have h₁ := hv hs h'.2.1
  simp only [Real.dist_eq] at h' h₁ ⊢
  let _ := S.curve_prob (μ := μ) H u
  have h₂ := pairing_diff (S.curve μ H u) (S.op_smooth u hφ).continuous (S.op_compact _ hc)
    (S.op_smooth t hφ).continuous (S.op_compact _ hc)
    (hu u ⟨hs,by linarith [(abs_lt.mp h'.1).2]⟩ t ⟨ht,by linarith⟩ h'.2.2)
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt h₂ h₁).trans_eq (add_halves ε))

theorem Controlled.timeEquation (h : S.Controlled) (hμ : SecondMoments μ) (hh : 0 < H)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    TimeEquation (fun t => pairing (S.curve μ H t) φ)
      (fun t => pairing (S.curve μ H t) (S.op t φ)) :=
  TimeEquation.of_deriv (h.cont hμ hh hφ.continuous hc) (h.op_cont hμ hh hφ hc)
    (fun _ ht => h.deriv hμ hh hφ hc ht)

theorem Controlled.linearLaw (h : S.Controlled) (hμ : SecondMoments μ) (hh : 0 < H)
    (hd : 2 ≤ d) {M : ℝ → Fin d → ℝ}
    (hop : ∀ t, 0 ≤ t → ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → S.op t φ = backward (M t) φ) :
    LinearLaw M (S.curve μ H) := by
  refine ⟨hd,fun t _ => S.curve_prob _ t,fun _ ht => h.second hμ hh ht,
    fun _ ht => h.bounded hμ hh ht,fun _ hφ hc => h.cont hμ hh hφ hc,?_⟩
  intro φ hφ hc
  exact (h.timeEquation hμ hh hφ hc).congr_on (fun _ _ => rfl)
    (fun t ht => by rw [hop t ht φ hφ])

end System
end
end Landau.Velocity.Walk
