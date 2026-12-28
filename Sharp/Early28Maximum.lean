module
public import Sharp.Early28Band
public import Sharp.Slice28Above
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

namespace Early
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T : ℝ}

open Landau.Velocity.Walk
variable {g f : ℝ → ℝ}

def Outer (g : ℝ → ℝ) : Prop :=
  ∀ ξ : Curve 3, MomentFlow ξ →
    ∀ k, MinDiffusion (ξ 0) (diffusivity (ξ 0) k) →
      ∀ t ∈ Ioc 0 Three.gate, g t < diffusivity (ξ 0) k → ScaledD ξ t ≤ 4

theorem outer_fifth : Outer (fun _ => 1/5) := by
  intro ξ hv k hk t ht h
  exact FastLateD3Min.cap_all hv
    ⟨by norm_num,by norm_num,fun i => h.le.trans (hk.2.2 i)⟩ ht.1

theorem Outer.min (hf : Outer f) (hg : Outer g) : Outer (fun t => min (f t) (g t)) := by
  intro ξ hv k hk t ht h
  exact (min_lt_iff.mp h).elim (hf ξ hv k hk t ht) (hg ξ hv k hk t ht)

theorem four_mem (a b : ℝ) (g : ℝ → ℝ) : (4:ℝ) ∈ scores a b g := Or.inl rfl

theorem Window.score_interior (ha : Window a b) (hg : Outer g)
    (hr : r ∈ upperBounds (scores a b g)) {ξ : Curve 3} (hv : MomentFlow ξ)
    (ht : 0 < t) (hb : t ≤ Three.gate) : ScaledD ξ t ≤ r := by
  have hu := hr (four_mem a b g)
  rcases le_or_gt t a with he|he
  · exact (ha.early ξ hv.toNormalizedWeak.toWeak (hv.normal 0 le_rfl).normalized
      t ⟨ht,he⟩).trans hu
  obtain ⟨k,hk⟩ := Small.min_exists hv
  rcases le_or_gt (diffusivity (ξ 0) k) b with hδ|hδ
  · exact (ha.small hv hδ ht).trans hu
  rcases le_or_gt (diffusivity (ξ 0) k) (g t) with hl|hl
  · by_contra! hh
    obtain ⟨E,_,_,_⟩ := universal_realization h3
    obtain ⟨m,A,hm,hA,hd,hbad⟩ :=
      atomic_violation_symmetric h3 E hv ht (by linarith only [hu]) hh
    have hx (i : Fin 3) : Thin.delta (Peak.code A) i = diffusivity (ξ 0) i := by
      rw [Thin.delta_code,diffusivity,hd]
      rfl
    apply hbad.not_ge
    rw [← Peak.code_eq h3 E hA ht]
    apply hr
    refine mem_scores (by norm_num at hm;exact hm)
      ⟨Peak.code_valid hA,⟨he.le,hb⟩,fun i => ?_,k,?_⟩
    · rw [hx]
      exact hδ.le.trans (hk.2.2 i)
    rw [hx]
    exact hl
  exact (hg ξ hv k hk t ⟨ht,hb⟩ hl).trans hu

theorem Window.upper (ha : Window a b) (hg : Outer g)
    (hr : r ∈ upperBounds (scores a b g)) : Twin.bestConstant 3 ≤ r := by
  apply (supremum_iff h3).mpr
  intro ξ hv t ht
  rcases le_total t Three.gate with he|he
  · exact ha.score_interior hg hr hv ht he
  have h4 := hr (four_mem a b g)
  apply slice_continue_above hv Three.gate_pos he (by norm_num;exact h4)
    (ha.score_interior hg hr hv Three.gate_pos le_rfl)
  intro x hx n hn
  have hc := FastLateD3.actual_slice_cost hv (Three.gate_pos.trans_le hx.1) n hn
    (Three.gate_scale.ge.trans (scale_order.mpr hx.1))
  norm_num
  exact hc

/-- For every admissible envelope the maximum gives the full optimal
constant, even if it is strictly larger than four. -/
theorem Window.maximum (ha : Window a b) (hg : Outer g) (hc : Continuous g) :
    IsGreatest (scores a b g) (Twin.bestConstant 3) := by
  obtain ⟨x,hx⟩ := (compact_scores ha.time b hc).exists_isGreatest ⟨4,four_mem a b g⟩
  rwa [le_antisymm (ha.upper hg hx.2) (scores_upper ha.time hx.1)]

#print axioms Window.upper
#print axioms Window.maximum

end Early

end Dual

end
end Landau.Sharp
