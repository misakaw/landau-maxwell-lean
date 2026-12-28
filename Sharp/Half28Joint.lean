module
public import Sharp.Half28Frame
public import Sharp.Half28Ring
public import Sharp.Slide28Reduction
public import Sharp.Boost28Result
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Half

open Landau.Dynamics Landau.Velocity.Atom

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {β : ℝ}

open Landau.Sharp.Dual Landau.Sharp.Dual.Prompt Landau.Sharp.Dual.Prompt.Slide
variable {ρ : Measure (Space 3)} {k : Fin 3} {v : Space 3}

def annulus (x δ u : ℝ) : Prop :=
  δ^2*(1+48*x)^2/(576*x) < u ∧ u < 256*x/(1+48*x)^2

theorem narrow (hn : Standard ρ) (ht : 0 < t) (hs : Boost.inside t (diffusivity ρ k))
    (hv : exceptional ρ t k v) :
    annulus (Axial.timeX t) (diffusivity ρ k) (r2 (Shift.off k v)) := by
  have hx := Axial.timeX_pos ht
  have hd := lt_trans (by positivity : 0 < (Axial.timeX t)^3) hs.2.1
  have hh := small (Boost.smaller hs ht)
  exact ring_bound hx hd (r2_nonneg (Shift.off k v)) hv (side hn ht hh k v)

theorem fail_first {ξ : Curve 3} (hv : MomentFlow ξ) (ht : 0 < t)
    (hk : MinDiffusion (ξ 0) (diffusivity (ξ 0) k)) (hh : 4 < ScaledD ξ t) :
    2*Real.sqrt (Axial.timeX t)*threshold t (diffusivity (ξ 0) k) < Lift.first (ξ 0) (e k) ∧
    4*diffusivity (ξ 0) k < Real.sqrt 3*Lift.first (ξ 0) (e k) := by
  refine ⟨?_,lt_of_not_ge fun h => hh.not_ge (Half.frame hv hk h ht)⟩
  have hi := Lift.integrable_distance (hv.normal 0 le_rfl).normalized (e k)
  rw [funext (Lift.distance_axis k)] at hi
  unfold Lift.first
  simp only [Lift.distance_axis]
  exact lt_of_not_ge fun h => hh.not_ge (Half.from_first hv ht hk hi h)

/-- A strict violation of the global cap must satisfy all the displayed
necessary conditions at the very same finite cloud, axis and time. -/
theorem reduction : ∃ a b A, 0 < a ∧ 0 < b ∧ 0 < A ∧ Detector A ∧
    ∀ E : Experiment 3, 4 < Twin.bestConstant 3 ↔
      ∃ m : ℕ, m ≤ 10 ∧ ∃ (C : Cloud (Fin m) 3) (k : Fin 3) (t : ℝ),
        Standard C.start ∧ MinDiffusion C.start (diffusivity C.start k) ∧
        b < diffusivity C.start k ∧ a < t ∧ Boost.inside t (diffusivity C.start k) ∧
        2*Real.sqrt (Axial.timeX t)*threshold t (diffusivity C.start k) < Lift.first C.start (e k) ∧
        4*diffusivity C.start k < Real.sqrt 3*Lift.first C.start (e k) ∧
        threshold t (diffusivity C.start k) < deriv (Shift.cloudEnergy C k t) 1 ∧
        (1/(192*Axial.timeX t)+1/2)*diffusivity C.start k <
          ∑ i, C.p i * change C.start t k (C.z i) ∧
        (∃ i, exceptional C.start t k (C.z i) ∧ breach C.start k t A (C.z i) ∧
          annulus (Axial.timeX t) (diffusivity C.start k) (r2 (Shift.off k (C.z i))) ∧
          b/8 < change C.start t k (C.z i)) ∧
        4 < ScaledD (E.pathLaw C.start) t := by
  obtain ⟨A,hp,hA⟩ := detector
  obtain ⟨a,b,ha,hb,hw⟩ := Boost.counterexample_iff
  refine ⟨a,b,A,ha,hb,hp,hA,fun E => ?_⟩
  rw [hw E]
  constructor
  · rintro ⟨m,hc,C,k,t,hn,hm,hd,ht,hs,hh⟩
    have ht' := ha.trans ht
    obtain ⟨hv,he⟩ := E.velocity_solution hn Early.h3
    obtain ⟨hg,_,hl,i,hi,hv'⟩ := Slide.detect hA hv he ht' hm (Boost.smaller hs ht') hh
    have hx := fail_first hv ht' (k := k) (by rw [he];exact hm) hh
    rw [he] at hx
    exact ⟨m,hc,C,k,t,hn,hm,hd,ht,hs,hx.1,hx.2,hg,hl,⟨i,hi,hv',narrow hn ht' hs hi,
      lt_trans (by linarith only [hd]) (hv'.gap ht')⟩,hh⟩
  rintro ⟨m,hc,C,k,t,hn,hm,hd,ht,hs,_,_,_,_,_,hh⟩
  exact ⟨m,hc,C,k,t,hn,hm,hd,ht,hs,hh⟩

#print axioms narrow
#print axioms reduction

end Half

end
end Landau.Sharp
