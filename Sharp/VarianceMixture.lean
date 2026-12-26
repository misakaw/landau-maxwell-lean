module
public import Sharp.BrownianEnergy
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → ℝ}

def varianceMix (P : Measure Ω) (A : Ω → ℝ) (c : ℝ≥0) : Measure ℝ :=
  (P.prod (gaussianReal 0 1)).map (fun u => Real.sqrt ((c:ℝ) + A u.1) * u.2)

theorem varianceMix_char (ha : AEMeasurable A P) (hn : 0 ≤ᵐ[P] A) (c : ℝ≥0) :
    IsProbabilityMeasure (varianceMix P A c) ∧ ∀ ξ : ℝ,
      charFun (varianceMix P A c) ξ = Complex.exp (-(c:ℂ)*ξ^2/2) *
        ((∫ ω, Real.exp (-(ξ^2 * A ω)/2) ∂P : ℝ) : ℂ) := by
  let G := gaussianReal 0 1
  let V := fun u : Ω × ℝ => Real.sqrt ((c:ℝ)+A u.1) * u.2
  have hm : AEMeasurable V (P.prod G) := by
    have h : AEMeasurable (fun u : Ω × ℝ => A u.1) (P.prod G) :=
      ha.comp_fst
    exact (aemeasurable_const.add h).sqrt.mul measurable_snd.aemeasurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance, ?_⟩
  intro ξ
  let F := fun u : Ω × ℝ => Complex.exp ((ξ:ℂ) * (V u : ℂ) * Complex.I)
  have hprod : Integrable F (P.prod G) := by
    apply Integrable.of_bound (by unfold F; fun_prop) 1
    filter_upwards with u
    simp [F, Complex.norm_exp]
  unfold varianceMix
  rw [charFun_apply_real, integral_map hm (by fun_prop)]
  change (∫ u, F u ∂P.prod G) = _
  rw [integral_prod _ hprod, ← integral_complex_ofReal, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hn] with ω hω
  let a := Real.sqrt ((c:ℝ) + A ω)
  have hs : a^2 = (c:ℝ) + A ω := Real.sq_sqrt (add_nonneg c.coe_nonneg hω)
  have he : (∫ y, F (ω,y) ∂G) = charFun G (ξ * a) := by
    rw [charFun_apply_real]
    apply integral_congr_ae
    filter_upwards with y
    unfold F V a
    push_cast
    congr 1
    ring
  rw [he, charFun_gaussianReal, Complex.ofReal_exp, ← Complex.exp_add]
  push_cast
  have hs' := congrArg Complex.ofReal hs
  push_cast at hs'
  congr 1
  simp only [mul_pow, hs']
  ring

end
end Landau.Sharp
