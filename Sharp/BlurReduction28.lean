module
public import Sharp.BlurUniform28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur.Plane

open Landau.Dynamics Landau.Velocity.Atom

variable {u δ c B : ℝ} {η : Measure (Space 2)} {j i : Fin 2}


/-- The same strict inequality holds without a finiteness assumption on
the initial law. The atomic reduction preserves every diagonal entry. -/
theorem unbounded_cone :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ScoreControl t → ReferenceBounds t →
      ∀ ξ : Curve 2, MomentFlow ξ → ∀ j, diffusivity (ξ 0) j ≤ scale t/10000 →
        ScaledD ξ t + 2/25*(Real.exp (2*t)-1) ≤ 3 := by
  obtain ⟨E,_,_,_⟩ := universal_realization (d:=2) le_rfl
  filter_upwards [small_scale,finite_cone] with t ht hh
  intro hI hb ξ hn j hd
  let C := 3-2/25*(Real.exp (2*t)-1)
  have hc : 0 ≤ C := by
    have hf : Real.exp (2*t) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [ht.2.1])
    unfold C
    linarith only [hf,Real.exp_one_lt_d9]
  rw [← le_sub_iff_add_le]
  by_contra! h
  obtain ⟨ρ,hs,ha,hm,hl⟩ := atomic_violation E le_rfl hn ht.1 hc h
  obtain ⟨s,_,A,rfl⟩ := ha.cloud hs.prob
  have hj : diffusivity A.start j ≤ scale t/10000 := by
    rw [diffusivity,hm];exact hd
  have := hs.prob
  obtain ⟨hv,he⟩ := E.velocity_solution hs le_rfl
  exact hl.not_ge (le_sub_iff_add_le.mpr (hh hI hb _ A _ hv he hs j hj))

theorem reduction :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ScoreControl t → ReferenceBounds t →
      ∀ ξ : Curve 2, MomentFlow ξ → ScaledD ξ t ≤ 3 := by
  filter_upwards [small_scale,unbounded_cone,Thin.moment_cap (d:=2) le_rfl
    (show (0:ℝ) < 1/10000 by norm_num)] with t ht hz h
  intro hI hb ξ hn
  by_cases hh : ∀ i, 1/10000*t ≤ diffusivity (ξ 0) i
  · exact (h ξ hn hh).trans_eq (by norm_num)
  push Not at hh
  obtain ⟨j,hj⟩ := hh
  have hu : 999/1000 ≤ Real.exp (-2*t) := by
    have he := ht.2.2
    rw [scale] at he
    linarith
  have hd : diffusivity (ξ 0) j ≤ scale t/10000 := by
    linarith only [hj,time_upper hu rfl ht.1,(scale_range ht.1).1]
  have hp := Real.one_lt_exp_iff.mpr (show 0 < 2*t by linarith [ht.1])
  linarith only [hz hI hb ξ hn j hd,hp]

#print axioms unbounded_cone
#print axioms reduction

end Blur.Plane

end
end Landau.Sharp
