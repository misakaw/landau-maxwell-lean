module
public import Sharp.Slide28Cloud
public import Sharp.Slide28Detect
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

namespace Prompt.Slide
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

open Landau.Velocity.Walk Landau.Paper.TwoBeamAudit
variable {ι : Type} [Fintype ι] {C : Cloud ι 3} {ξ : Curve 3} {A : ℝ}

theorem detect (hA : Detector A) (hv : MomentFlow ξ) (he : ξ 0 = C.start)
    (ht : 0 < t) (hm : MinDiffusion C.start (diffusivity C.start k))
    (hs : inside t (diffusivity C.start k)) (hh : 4 < ScaledD ξ t) :
    threshold t (diffusivity C.start k) < deriv (Shift.cloudEnergy C k t) 1 ∧
    ¬ Shift.Rays C.start k t (1/24+2*t) ∧
    (1/(192*Axial.timeX t)+1/2)*diffusivity C.start k <
      ∑ i, C.p i * change C.start t k (C.z i) ∧
    ∃ i, exceptional C.start t k (C.z i) ∧ breach C.start k t A (C.z i) := by
  have hn : Standard C.start := he ▸ hv.normal 0 le_rfl
  have hx := Axial.timeX_pos ht
  have hd := lt_trans (by positivity : 0 < (Axial.timeX t)^3) hs.2.1
  have hb := small hs
  have hg := lt_of_not_ge fun h => hh.not_ge (cloud hv he ht hm hs h)
  exact ⟨hg,fun h => hg.not_ge (from_rays hn ht h),
    lt_of_not_ge fun h => hg.not_ge (average_step hn ht hb h),hA.find hn ht hb hd hg⟩

/-- A failure of the global cap would require a genuine finite
counterexample at one time, with an entropy increase at a bounded
individual label. Keeping the last inequality is essential for the
converse. -/
theorem reduction : ∃ a b A, 0 < a ∧ 0 < b ∧ 0 < A ∧ Detector A ∧
    ∀ E : Experiment 3, 4 < Twin.bestConstant 3 ↔
      ∃ m : ℕ, m ≤ 10 ∧ ∃ (C : Cloud (Fin m) 3) (k : Fin 3) (t : ℝ),
        Standard C.start ∧ MinDiffusion C.start (diffusivity C.start k) ∧
        b < diffusivity C.start k ∧ a < t ∧ inside t (diffusivity C.start k) ∧
        threshold t (diffusivity C.start k) < deriv (Shift.cloudEnergy C k t) 1 ∧
        (1/(192*Axial.timeX t)+1/2)*diffusivity C.start k <
          ∑ i, C.p i * change C.start t k (C.z i) ∧
        (∃ i, exceptional C.start t k (C.z i) ∧ breach C.start k t A (C.z i) ∧
          b/8 < change C.start t k (C.z i)) ∧
        4 < ScaledD (E.pathLaw C.start) t := by
  obtain ⟨A,hp,hA⟩ := detector
  obtain ⟨a,b,ha,hb,hw⟩ := Prompt.counterexample_iff
  refine ⟨a,b,A,ha,hb,hp,hA,fun E => ?_⟩
  rw [hw E]
  constructor
  · rintro ⟨m,hc,C,k,t,hn,hm,hd,ht,hs,hh⟩
    have ht' := ha.trans ht
    obtain ⟨hv,he⟩ := E.velocity_solution hn Early.h3
    obtain ⟨hg,_,hl,i,hi,hv'⟩ := detect hA hv he ht' hm hs hh
    exact ⟨m,hc,C,k,t,hn,hm,hd,ht,hs,hg,hl,⟨i,hi,hv',
      lt_trans (by linarith only [hd]) (hv'.gap ht')⟩,hh⟩
  rintro ⟨m,hc,C,k,t,hn,hm,hd,ht,hs,_,_,_,hh⟩
  exact ⟨m,hc,C,k,t,hn,hm,hd,ht,hs,hh⟩

theorem enough (hA : Detector A)
    (hh : ∀ (ρ : Measure (Space 3)), Standard ρ → ∀ k,
      MinDiffusion ρ (diffusivity ρ k) → ∀ t, 0 < t → inside t (diffusivity ρ k) →
        ∀ v, ¬ breach ρ k t A v) : Twin.bestConstant 3 = 4 := by
  obtain ⟨a,b,ha,_,hw⟩ := Prompt.counterexample_iff
  have hl := (Twin.proposition_eight Early.h3).1
  norm_num at hl
  apply le_antisymm _ hl
  by_contra! he
  obtain ⟨E,_,_,_⟩ := universal_realization Early.h3
  obtain ⟨m,_,C,k,t,hn,hm,_,ht,hs,hbad⟩ := (hw E).mp he
  obtain ⟨hv,hu⟩ := E.velocity_solution hn Early.h3
  obtain ⟨_,_,_,i,_,hi⟩ := detect hA hv hu (ha.trans ht) hm hs hbad
  exact hh _ hn _ hm _ (ha.trans ht) hs _ hi

#print axioms detect
#print axioms reduction
#print axioms enough

end Prompt.Slide

end Dual

end
end Landau.Sharp
