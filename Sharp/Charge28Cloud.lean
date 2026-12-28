module
public import Sharp.Charge28Upper
public import Sharp.Charge28Final
public import Sharp.Prompt28Bound
public import Sharp.Early28Result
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

namespace Prompt
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ : ℝ}

open Landau.Velocity.Walk
variable {ξ : Curve 3}

theorem cloud {ι : Type} [Fintype ι] {C : Cloud ι 3}
    (hv : MomentFlow ξ) (he : ξ 0 = C.start) (ht : 0 < t)
    (hm : MinDiffusion C.start (diffusivity C.start k))
    (hz : Zone (Axial.timeX t) (diffusivity C.start k))
    (hc : ∀ s ∈ Ioc 0 t, TaxBound C.start k s)
    (hs : Digits.D3.Safe (Axial.timeX t) (diffusivity C.start k)) :
    ScaledD ξ t ≤ 4 := by
  have hn : Standard C.start := he ▸ hv.normal 0 le_rfl
  have hk (i : Fin 3) : Velocity.diagonal C.start i ≤ Velocity.diagonal C.start k := by
    have hh := hm.2.2 i
    unfold diffusivity at hh
    have hc' := (div_le_div_iff_of_pos_right (order_pos Early.h3)).mp hh
    linarith only [hc']
  have hq := upper hv he ht hk hm hz hc
  have hl := amount_bound hn ht k (PH (Axial.timeX t) (diffusivity C.start k))
    (PC (Axial.timeX t) (diffusivity C.start k)) hz.weight_pos.1 hz.weight_pos.2
  have hh := Delta.scale_bound ht hz.pos (hq.trans (hl.trans (hz.finish hs)))
  norm_num at hh
  exact hh

/-- Uniform in all the initial laws and in the axis. -/
def Charges : Prop :=
  ∀ ρ : Measure (Space 3), Standard ρ → ∀ j : Fin 3, diffusivity ρ j ≤ 1/5 →
    ∀ s : ℝ, 0 < s → TaxBound ρ j s

theorem Charges.interior (hc : Charges) (hv : MomentFlow ξ)
    (hk : MinDiffusion (ξ 0) (diffusivity (ξ 0) k)) (ht : t ∈ Ioc 0 Three.gate)
    (hs : Digits.D3.Safe (Axial.timeX t) (diffusivity (ξ 0) k)) :
    ScaledD ξ t ≤ 4 := by
  rcases le_total (1/5) (diffusivity (ξ 0) k) with hl|hl
  · exact FastLateD3Min.cap_all hv
      ⟨by norm_num,by norm_num,fun i => hl.trans (hk.2.2 i)⟩ ht.1
  by_contra! hb
  obtain ⟨E,_,_,_⟩ := universal_realization Early.h3
  obtain ⟨m,A,_,hA,hd,hbad⟩ :=
    atomic_violation_symmetric Early.h3 E hv ht.1 (by norm_num) hb
  have hx (i : Fin 3) : diffusivity A.start i = diffusivity (ξ 0) i := by
    rw [diffusivity,hd]
    rfl
  have hy : MinDiffusion A.start (diffusivity A.start k) := by
    unfold MinDiffusion
    simp only [hx]
    exact hk
  have hz : Zone (Axial.timeX t) (diffusivity A.start k) :=
    ⟨Axial.timeX_pos ht.1,(Axial.timeX_mono ht.2).trans_eq Three.gate_time,
      hy.1,(hx k).trans_le hl⟩
  have : IsProbabilityMeasure A.start := hA.prob
  obtain ⟨hξ,he⟩ := E.velocity_solution hA Early.h3
  exact hbad.not_ge (cloud hξ he ht.1 hy hz
    (fun _ ht' => hc _ hA k hz.top _ ht'.1) (by rw [hx];exact hs))

theorem Charges.frame (hc : Charges) (hv : MomentFlow ξ)
    (hk : MinDiffusion (ξ 0) (diffusivity (ξ 0) k)) (ht : 0 < t)
    (hs : Digits.D3.Safe (Axial.timeX t) (diffusivity (ξ 0) k)) :
    ScaledD ξ t ≤ 4 := by
  rcases le_total t Three.gate with he|he
  · exact hc.interior hv hk ⟨ht,he⟩ hs
  exact FastLateD3.actual_continue hv Three.gate_pos he Three.gate_scale.ge
    (hc.interior hv hk ⟨Three.gate_pos,le_rfl⟩
      (Or.inl (by rw [Three.gate_time];norm_num)))

#print axioms cloud
#print axioms Charges.frame

end Prompt

end Dual

end
end Landau.Sharp
