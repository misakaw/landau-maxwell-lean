module
public import Sharp.PlaneCert28Strict
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneAxis

variable {f g : ℝ → ℝ} {T : ℝ}

theorem left_minimum (ht : 0 < t) (he : t ≤ T)
    (h : ∀ y ∈ Icc 0 T, f t ≤ f y) (hf : HasDerivAt f a t) : a ≤ 0 := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hf).1
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds ht)] with y hy hy'
  change y < t at hy
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (h y ⟨le_of_lt hy',hy.le.trans he⟩)) (sub_nonpos.mpr hy.le)

/-- No differentiability at the singular initial endpoint is needed. -/
def Dominates (f g : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ t ∈ Ioc 0 T, ∃ a, HasDerivAt f a t ∧ -4*f t + 2*g t < a

theorem nonnegative_minimum (ht : t ∈ Icc 0 T) (hf : 0 ≤ f 0) (hd : Dominates f g T)
    (hm : ∀ y ∈ Icc 0 T, f t ≤ f y) (hh : f t ≤ g t) : 0 ≤ f t := by
  rcases ht.1.eq_or_lt with h|h
  · rwa [← h]
  obtain ⟨a,ha,h'⟩ := hd t ⟨h,ht.2⟩
  linarith only [left_minimum h ht.2 hm ha,hh,h']

theorem pair_minimum (hT : 0 < T) (hfc : ContinuousOn f (Icc 0 T))
    (hgc : ContinuousOn g (Icc 0 T)) (hf : 0 ≤ f 0) (hg : 0 ≤ g 0)
    (hd : Dominates f g T) (hd' : Dominates g f T) :
    ∀ t ∈ Icc 0 T, 0 ≤ f t ∧ 0 ≤ g t := by
  have hc : ContinuousOn (fun x => min (f x) (g x)) (Icc 0 T) := by fun_prop
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) hc
  have h₁ (y) (hy : y ∈ Icc 0 T) : min (f x) (g x) ≤ f y :=
    (hm hy).trans (min_le_left _ _)
  have h₂ (y) (hy : y ∈ Icc 0 T) : min (f x) (g x) ≤ g y :=
    (hm hy).trans (min_le_right _ _)
  have hmin : 0 ≤ min (f x) (g x) := by
    rcases le_total (f x) (g x) with h|h
    · rw [min_eq_left h] at h₁ ⊢
      exact nonnegative_minimum hx hf hd h₁ h
    rw [min_eq_right h] at h₂ ⊢
    exact nonnegative_minimum hx hg hd' h₂ h
  exact fun t ht => ⟨hmin.trans (h₁ t ht),hmin.trans (h₂ t ht)⟩

theorem endpoint_positive (hT : 0 < T) (hd : Dominates f g T)
    (h : ∀ t ∈ Icc 0 T, 0 ≤ f t ∧ 0 ≤ g t) : 0 < f T := by
  by_contra! hh
  obtain ⟨a,ha,h'⟩ := hd T ⟨hT,le_rfl⟩
  have he := left_minimum hT le_rfl (fun y hy => hh.trans (h y hy).1) ha
  linarith only [he,h',hh,(h T ⟨hT.le,le_rfl⟩).2]

#print axioms pair_minimum
#print axioms endpoint_positive

end PlaneAxis

end
end Landau.Sharp
