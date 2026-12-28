module
public import Sharp.TangentStreams28
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Tangent

open ProbabilityTheory Landau.Velocity.Atom
open scoped NNReal

variable {q : ℕ} {j : Fin (q+1)} {v x : Space (q+1)} {c θ : ℝ}


variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem match_limits {X : ℕ → Ω → Space q × ℝ} {U : ℕ → Ω' → Space q × ℝ}
    {Z : Ω → Space q × ℝ} {T : Ω' → Space q × ℝ}
    (hX : ∀ n, Measurable (X n)) (hU : ∀ n, Measurable (U n))
    (hZ : Measurable Z) (hT : AEMeasurable T Q)
    (he : ∀ n, P.map (X n) = Q.map (U n))
    (hu : ∀ᵐ w ∂Q, Tendsto (fun n => U n w) atTop (𝓝 (T w)))
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hx : ∀ᵐ w ∂P, Tendsto (fun n => X (k n) w) atTop (𝓝 (Z w))) :
    P.map Z = Q.map T := by
  have hl := tendstoInDistribution_of_ae_tendsto
    (X := fun n => X (k n)) (fun n => (hX _).aemeasurable) hZ.aemeasurable hx
  have hr := tendstoInDistribution_of_ae_tendsto (X := U)
    (fun n => (hU _).aemeasurable) hT hu
  refine tendstoInDistribution_unique (fun n => X (k n)) hl
    ⟨(fun n => (hX _).aemeasurable),hT,?_⟩
  exact (hr.tendsto.comp hk).congr' (Eventually.of_forall fun n =>
    show (Q.map (U (k n))).toProbabilityMeasure = (P.map (X (k n))).toProbabilityMeasure by
      exact Subtype.ext (he (k n)).symm)

omit [IsProbabilityMeasure P] in
theorem common_subsequence {f g : ℕ → Ω → ℝ} {x y : Ω → ℝ}
    (hf : TendstoInMeasure P f atTop x) (hg : TendstoInMeasure P g atTop y) :
    ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧ ∀ᵐ w ∂P,
      Tendsto (fun n => f (u n) w) atTop (𝓝 (x w)) ∧
      Tendsto (fun n => g (u n) w) atTop (𝓝 (y w)) := by
  obtain ⟨u,hu,h1⟩ := hf.exists_seq_tendsto_ae
  have h' : TendstoInMeasure P (fun n => g (u n)) atTop y :=
    fun ε hε => (hg ε hε).comp hu.tendsto_atTop
  obtain ⟨v,hv,h2⟩ := h'.exists_seq_tendsto_ae
  refine ⟨u ∘ v,hu.tendsto_atTop.comp hv.tendsto_atTop,?_⟩
  filter_upwards [h1,h2] with w h₁ h₂
  exact ⟨h₁.comp hv.tendsto_atTop,h₂⟩

end Tangent

end
end Landau.Sharp
