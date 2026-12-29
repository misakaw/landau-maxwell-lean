module
public import Sharp.Spin29FisherBridge
public import Sharp.Energy28Limit
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Dual

def polynomial_score_approximation_of_Lp {d : ℕ} {μ : Measure (Space d)}
    {g : Space d → ℝ} (h : Tails μ) (hg : MemLp g 2 μ)
    (F : ℕ → Space d → ℝ) (k : ℕ → ℕ) (hF : ∀ n, Poly (k n) (F n))
    (c : Channel d)
    (hc : Tendsto (fun n => (h.lp ((hF n).channel c)).toLp
        (X c (F n))) atTop (𝓝 (hg.toLp g))) :
    PolynomialScoreApproximation μ g := by
  let V : ℕ → Lp ℝ 2 μ := fun n => (h.lp ((hF n).channel c)).toLp (X c (F n))
  have hconv : Tendsto V atTop (𝓝 (hg.toLp g)) := hc
  have hinner : Tendsto (fun n => ⟪V n,hg.toLp g⟫) atTop
      (𝓝 ⟪hg.toLp g,hg.toLp g⟫) := by
    have hcont : Continuous (fun v : Lp ℝ 2 μ => ⟪v,hg.toLp g⟫) :=
      continuous_id.inner continuous_const
    exact hcont.continuousAt.tendsto.comp hconv
  have hnorm : Tendsto (fun n => ‖V n‖) atTop (𝓝 ‖hg.toLp g‖) :=
    continuous_norm.continuousAt.tendsto.comp hconv
  refine ⟨fun n => X c (F n), ?_, ?_, ?_⟩
  · intro n
    exact ⟨k n,(hF n).channel c⟩
  · have hpairEq : ∀ n, (∫ x, X c (F n) x*g x ∂μ) = ⟪V n,hg.toLp g⟫ := by
      intro n
      exact (mean_inner (h.lp ((hF n).channel c)) hg).value
    have hpair := Tendsto.congr' (Eventually.of_forall fun n => (hpairEq n).symm) hinner
    simpa only [real_inner_self_eq_norm_sq, ← toLp_norm_sq hg] using hpair
  · have hnormEq : ∀ n, (∫ x, (X c (F n) x)^2 ∂μ) = ‖V n‖^2 := by
      intro n
      exact (toLp_norm_sq (h.lp ((hF n).channel c))).symm
    have hsq := hnorm.pow 2
    have hlim := Tendsto.congr' (Eventually.of_forall fun n => (hnormEq n).symm) hsq
    simpa only [← toLp_norm_sq hg] using hlim

theorem angular_fisher_of_polynomial_closure {d : ℕ} {u : Space d → ℝ}
    [IsProbabilityMeasure (law u)] (h : Tails (law u)) (hd : Detect (law u))
    (hu : TagFields u) {i j : Fin d} {K : ℝ}
    (hweak : ∀ {n : ℕ} (f : Space d → ℝ), Poly n f →
      (∫ x, rot i j f x ∂law u)^2 ≤ K*(∫ x, (f x)^2 ∂law u)) :
    ∫ x, (rot i j u x)^2 ∂law u ≤ K := by
  obtain ⟨U,hU,hc⟩ := mem_closure_iff_seq_limit.mp
    (h.closure hd hu.smooth hu.field)
  have hchoose (n : ℕ) : ∃ k, ∃ f : Space d → ℝ,
      Poly k f ∧ ∀ c, ⇑(U n c) =ᵐ[law u] X c f := hU n
  choose k F hF hEq using hchoose
  have hUeq (n : ℕ) : U n = strip (fun c => h.lp ((hF n).channel c)) := by
    apply PiLp.ext
    intro c
    exact Lp.ext ((hEq n c).trans (h.lp ((hF n).channel c)).coeFn_toLp.symm)
  let c : Channel d := .inr (i,j)
  have hconv : Tendsto (fun n => (h.lp ((hF n).channel c)).toLp (X c (F n)))
      atTop (𝓝 ((hu.field c).toLp (X c u))) := by
    have hproject := ((PiLp.continuous_apply _ _ c).tendsto
      (strip hu.field)).comp hc
    have hseqEq : (fun n => (U n).ofLp c) =
        (fun n => (h.lp ((hF n).channel c)).toLp (X c (F n))) := by
      funext n
      rw [hUeq n]
      rfl
    have htarget : (strip hu.field).ofLp c = (hu.field c).toLp (X c u) := rfl
    rw [htarget] at hproject
    exact hproject.congr' (Eventually.of_forall fun n => congrFun hseqEq n)
  have ha := polynomial_score_approximation_of_Lp h
    (by change MemLp (rot i j u) 2 (law u); exact hu.field c)
    F k hF c hconv
  exact angular_fisher_of_polynomial_dual hu h hweak ha

end Dual
end
end Landau.Sharp
