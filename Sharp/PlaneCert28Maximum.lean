module
public import Sharp.PlaneCert28Minimum
public import Sharp.PlaneCert28Barrier
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneAxis

variable {T : ℝ} {p q : ℝ → ℝ}

theorem positive_slacks (hu : chi T ≤ 1/5) (hs : StateEquation p q T) :
    Dominates (fun t => hotBar t - p t) (fun t => coldBar t - q t) T ∧
    Dominates (fun t => coldBar t - q t) (fun t => hotBar t - p t) T := by
  constructor
  · intro t ht
    have h := (ode_comparison ht.1 ((chi_mono ht.2).trans hu)).1
    refine ⟨_,(hotBar_deriv ht.1).sub (hs t ht).1,?_⟩
    simp only [hotBar_eq ht.1,coldBar_eq ht.1]
    linarith only [h]
  intro t ht
  have h := (ode_comparison ht.1 ((chi_mono ht.2).trans hu)).2
  refine ⟨_,(coldBar_deriv ht.1).sub (hs t ht).2,?_⟩
  simp only [hotBar_eq ht.1,coldBar_eq ht.1]
  linarith only [h]

/-- Strict comparison on the entire interval, starting at the common
singular endpoint. -/
theorem barrier_comparison (hT : 0 < T) (hu : chi T ≤ 1/5)
    (hp : ContinuousOn p (Icc 0 T)) (hq : ContinuousOn q (Icc 0 T))
    (hp₀ : p 0 = 0) (hq₀ : q 0 = 0) (hs : StateEquation p q T) :
    p T < linPbar (chi T) (remainder T) ∧ q T < linQbar (chi T) (remainder T) := by
  obtain ⟨h₁,h₂⟩ := positive_slacks hu hs
  have hpc : ContinuousOn hotBar (Icc 0 T) := by unfold hotBar;fun_prop
  have hqc : ContinuousOn coldBar (Icc 0 T) := by unfold coldBar;fun_prop
  have hl := pair_minimum hT (hpc.sub hp) (hqc.sub hq)
    (by norm_num [hotBar,hp₀]) (by norm_num [coldBar,hq₀]) h₁ h₂
  rw [← hotBar_eq hT,← coldBar_eq hT]
  have he := endpoint_positive hT h₁ hl
  have he' := endpoint_positive hT h₂ (fun y hy => (hl y hy).symm)
  exact ⟨sub_pos.mp he,sub_pos.mp he'⟩

#print axioms barrier_comparison

end PlaneAxis

end
end Landau.Sharp
