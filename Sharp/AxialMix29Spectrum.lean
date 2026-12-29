module
public import Sharp.AxialMix29Law
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace AxialMix
variable {d : ℕ}

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular Landau.Velocity.Walk
open ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V W : Ω → ℝ} {c v a b x y : ℝ}
variable {q : ℕ} {B : Fin q → ℝ≥0 → Ω → ℝ} {s : ℝ≥0}
  {z w : Space q} {σ : ℝ → ℝ → Measure ℝ}

theorem noise_cont (hs : 0 < s) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Continuous (shiftNoise μ (gaussianPDFReal 0 s)) := by
  have hp : 0 < (s:ℝ) := hs
  have he (x y : ℝ) : gaussianPDFReal 0 s (x-y) = normal s (x-y) :=
    (normal_pdf _ _).symm
  refine continuous_of_dominated (μ:=μ) (F:=fun x y => gaussianPDFReal 0 s (x-y))
    (bound:=fun _ => bound s) ?_ ?_ (integrable_const _) ?_
  · exact fun x => ((measurable_gaussianPDFReal 0 s).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
  · intro x
    refine ae_of_all _ fun y => ?_
    rw [he]
    exact normal_bound hp le_rfl _
  refine ae_of_all _ fun y => ?_
  simp only [he,normal_eq]
  fun_prop

theorem density_eq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ x, 0 < f x) (hq : ∀ x, 0 < g x)
    (he : lineLaw f = lineLaw g) : f = g := by
  have hm : (lineLaw f).rnDeriv volume =ᵐ[volume] fun x => ENNReal.ofReal (f x) :=
    Measure.rnDeriv_withDensity volume hf.measurable.ennreal_ofReal
  have hn : (lineLaw g).rnDeriv volume =ᵐ[volume] fun x => ENNReal.ofReal (g x) :=
    Measure.rnDeriv_withDensity volume hg.measurable.ennreal_ofReal
  rw [he] at hm
  refine Measure.eq_of_ae_eq (μ:=volume) ?_ hf hg
  filter_upwards [hm.symm.trans hn] with x hx
  simpa only [ENNReal.toReal_ofReal (hp x).le,ENNReal.toReal_ofReal (hq x).le] using
    congrArg ENNReal.toReal hx

theorem Valid.spectrum [IsProbabilityMeasure P] (hv : Valid c V)
    (hb : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i o t => B i t o) P)
    (hs : 0 < s) (hσ : SpectralFamily q σ)
    (he : ∀ᵐ o ∂P, V o = (s:ℝ)+totalPin B z w o) :
    density P V = spectralDensity σ s (r2 (w+(2:ℝ) • z)) (r2 w) := by
  have hl := (spectral_unique hσ hs.ne' (r2_nonneg _) (r2_nonneg _) _).mp
    (bridge_sine_law hb hi s z w)
  have := hσ.prob (r2 (w+(2:ℝ) • z)) (r2 w)
  exact density_eq (hv.density_cont P) (noise_cont hs _) (hv.density_pos P)
    (fun x => ((spectral_densities hσ hs.ne').bound _ _
      (r2_nonneg _) (r2_nonneg _) x).1) ((hv.variance_law _ s he).symm.trans hl)

#print axioms Valid.spectrum

end AxialMix
end
end Landau.Sharp
