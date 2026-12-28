module
public import Sharp.Lift28Exact
public import Sharp.ScaledDual
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Lift

open Landau.Velocity.Atom

open Landau.Velocity.Walk

/-- A strict violation survives while exactly preserving a further
statistic of the initial law, possibly unbounded. -/
theorem witness [NeZero d] (hd : 2 ≤ d) (E : Experiment d)
    (hv : MomentFlow ν) (ht : 0 < t) {B : ℝ} (h : B < ScaledD ν t)
    {g : Space d → ℝ} (hc : Continuous g) (hi : Integrable g (ν 0)) :
    ∃ (I : Type) (_ : Fintype I) (C : Cloud I d),
      Fintype.card I ≤ d+d*(d+1)/2+3 ∧ Standard C.start ∧
      diffusivity C.start = diffusivity (ν 0) ∧
      (∫ x, g x ∂C.start) = (∫ x, g x ∂ν 0) ∧ B < ScaledD (E.pathLaw C.start) t := by
  have hn := hv.normal 0 le_rfl
  have : IsProbabilityMeasure (ν 0) := hn.prob
  obtain ⟨hu,he⟩ := E.velocity_solution hn hd
  have h' : B < ScaledD (E.pathLaw (ν 0)) t := by
    unfold ScaledD dissipationAt at h ⊢
    rwa [hu.unique hv he ht.le]
  obtain ⟨F,G,hfg,hpay⟩ := (scaled_violation E hd hn ht B).mp h'
  let f := payoff (prescribed (ν 0) t) F G
  let u := pullTest E (ν 0) t f
  have hcont : Continuous u := pullTest_continuous _ _ _ _
  have hint : Integrable u (ν 0) := by
    apply (integrable_const ‖f‖).mono' hcont.aestronglyMeasurable
    filter_upwards with z
    have hp : ∀ᵐ w ∂E.P, ‖f (E.velocity (ν 0) t (w,z))‖ ≤ ‖f‖ :=
      ae_of_all _ fun w => f.norm_coe_le_norm _
    simpa [u,pullTest] using norm_integral_le_of_norm_le_const hp
  let q : Fin 2 → Space d → ℝ := ![u,g]
  have hq : ∀ i, Continuous (q i) := by
    intro i
    fin_cases i
    · exact hcont
    · exact hc
  have hq' : ∀ i, Integrable (q i) (ν 0) := by
    intro i
    fin_cases i
    · exact hint
    · exact hi
  obtain ⟨I,hI,C,hcard,hC,hh,hm⟩ := preserve hn hq hq'
  have hdif := diffusion_match hh
  refine ⟨I,hI,C,?_,hC,hdif,hm 1,?_⟩
  · rw [Fintype.card_fin] at hcard
    omega
  have heq : prescribed C.start t = prescribed (ν 0) t := by
    funext i
    rw [prescribed,prescribed,hdif]
  apply (scaled_violation E hd hC ht B).mpr
  refine ⟨F,G,hfg,?_⟩
  rw [heq,pullTest_integral E hC (μ := C.start) rfl]
  have hE : (∫ z, pullTest E (ν 0) t f z ∂C.start) = ∫ z, u z ∂ν 0 := hm 0
  rw [pullTest_integral E hC hdif t f] at hE
  exact hpay.trans_eq hE.symm

#print axioms witness

end Lift

end
end Landau.Sharp
