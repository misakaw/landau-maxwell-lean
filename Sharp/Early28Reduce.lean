module
public import Sharp.Early28Link
public import Sharp.Beam28Weak
public import Sharp.ThinConcentration28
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

variable {ξ : Curve 3} {τ : ℕ → ℝ} {γ : ℕ → Curve 3}

theorem failure (ht : 0 < t) (hs : Entropy t) (hv : MomentFlow ξ)
    (hk : MinDiffusion (ξ 0) (diffusivity (ξ 0) k)) (hb : 4 < ScaledD ξ t) :
    ∃ μ₀ : Measure (Space 3), Standard μ₀ ∧
      diffusivity μ₀ k = diffusivity (ξ 0) k ∧ ¬ Certificate μ₀ k t := by
  have hp : 0 < diffusivity (ξ 0) k := by
    rcases hk.1.eq_or_lt with he|he
    · have hx := Small.hot_diff h3 (μ:=ξ 0) (e:=k) he.symm
      rw [mul_zero,sub_zero] at hx
      exact False.elim (hb.not_ge (Three.axial hv (k:=k) hx ht))
    exact he
  obtain ⟨E,_,_,_⟩ := universal_realization h3
  obtain ⟨ρ,hρ,hfew,hdiag,hviol⟩ := atomic_violation (E:=E) h3 hv ht (by norm_num) hb
  have : IsProbabilityMeasure ρ := hρ.prob
  obtain ⟨_,_,A,hA⟩ := FewAtoms.cloud hfew hρ.prob
  have hu (i : Fin 3) : diffusivity ρ i = diffusivity (ξ 0) i := by
    rw [diffusivity,hdiag]
    rfl
  refine ⟨ρ,hρ,hu k,fun hc => ?_⟩
  have hm (i : Fin 3) : Velocity.diagonal A.start i ≤ Velocity.diagonal A.start k := by
    rw [hA,hdiag,hdiag]
    have hh := hk.2.2 i
    unfold diffusivity at hh
    have hv' := (div_le_div_iff_of_pos_right (order_pos h3)).mp hh
    linarith only [hv']
  have hd (i : Fin 3) : 0 < diffusivity A.start i := by
    rw [hA,hu]
    exact hp.trans_le (hk.2.2 i)
  obtain ⟨hflow,he⟩ := E.velocity_solution hρ h3
  exact hviol.not_ge (cloud hflow (he.trans hA.symm) hm hd ht hs (hA.symm ▸ hc))

theorem concentration (hT : Tendsto τ atTop (𝓝[>] 0)) (ht : ∀ n, 0 < τ n)
    (hv : ∀ n, MomentFlow (γ n))
    (hk : ∀ n, MinDiffusion (γ n 0) (diffusivity (γ n 0) k))
    (hb : ∀ n, 4 < ScaledD (γ n) (τ n)) :
    Tendsto (fun n => diffusivity (γ n 0) k / τ n) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    exact Eventually.of_forall fun n => hx.trans_le (div_nonneg (hk n).1 (ht n).le)
  intro x hx
  obtain ⟨ε,hε,he⟩ := Thin.strict_gap h3 x hx
  filter_upwards [hT.eventually he] with n hn
  apply (div_lt_iff₀ (ht n)).mpr
  by_contra! h
  have hu := hn (γ n) (hv n) (fun i => h.trans ((hk n).2.2 i))
  norm_num at hu
  linarith only [hu,hε,hb n]

#print axioms failure
#print axioms concentration

end Early

end Dual

end
end Landau.Sharp
