module
public import Sharp.TangentQVLimit28
public import Sharp.TangentDensity28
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


open scoped MeasureTheory

def first (j : Fin (q+1)) (v : Space (q+1)) (x : Space (q+1)) :=
  (normalize j v 1 x).1

def last (j : Fin (q+1)) (v : Space (q+1)) (x : Space (q+1)) :=
  (normalize j v 1 x).2

theorem path_identification (hq : 0 < q) (hc : 0 ≤ c)
    (j : Fin (q+1)) (v : Space (q+1)) :
    ∃ B : Fin q → ℝ≥0 → Records (q+1) → ℝ, ∃ P : Measure (Records (q+1)),
      IsProbabilityMeasure P ∧ (∀ i, IsBrownianReal (B i) P) ∧
      iIndepFun (fun i w t => B i t w) P ∧
      (Moving.tangent j c v).map (normalize j v 1) =
        pathLaw P B (floorVar q c) (offset j v) := by
  obtain ⟨E,he,_,_⟩ := universal_realization (show 2 ≤ q+1 by omega)
  exact ⟨traceB E 0 0,E.P,inferInstance,traceB_standard E he hq 0 0,
    traceB_indep E he 0 0,identified_nonnegative E he hq hc j v (error_limit E he hq j _)⟩

theorem spectral_terminal (hq : 0 < q) (hc : 0 ≤ c) (j : Fin (q+1)) (v : Space (q+1))
    {ρ : ℝ → ℝ → Measure ℝ} (hρ : SpectralFamily q ρ) :
    (Moving.tangent j c v).map (normalize j v 1) =
      volume.withDensity (fun y => ENNReal.ofReal
        (jointDensity (spectralDensity ρ (floorVar q c)) (offset j v) y)) := by
  obtain ⟨B,P,hp,hb,hi,he⟩ := path_identification hq hc j v
  exact he.trans (path_joint_density hb hi (floorVar_pos hq hc).ne' hρ _)

/-- Conditional distribution under the actual tangent law. The exceptional
set is Lebesgue-null in the transverse variable. -/
theorem conditional_spectrum (hq : 0 < q) (hc : 0 ≤ c) (j : Fin (q+1)) (v : Space (q+1))
    {ρ : ℝ → ℝ → Measure ℝ} (hρ : SpectralFamily q ρ) :
    (Moving.tangent j c v).map (first j v) =
      Measure.pi (fun _ : Fin q => gaussianReal 0 2) ∧
    ∀ᵐ w ∂volume, condDistrib (last j v) (first j v) (Moving.tangent j c v) w =
      lineLaw (spectralDensity ρ (floorVar q c) (r2 (w+(2:ℝ) • offset j v)) (r2 w)) := by
  obtain ⟨B,P,hp,hb,hi,he⟩ := path_identification hq hc j v
  have hx := rawEndpoint_meas hb
  have hy := pathSignal_meas hb (floorVar q c) (offset j v)
  have hm : Measurable (normalize j v 1) := (normalize_cont _ _ _).measurable
  have h1 : Measurable (first j v) := hm.fst
  have h2 : Measurable (last j v) := hm.snd
  have hmarg : (Moving.tangent j c v).map (first j v) =
      (P.prod (gaussianReal 0 1)).map (rawEndpoint B) := by
    change (Moving.tangent j c v).map (Prod.fst ∘ normalize j v 1) = _
    rw [← Measure.map_map measurable_fst hm,he,pathLaw]
    exact AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hx.prodMk hy)
  have hgauss := hmarg.trans (rawEndpoint_map hb hi)
  have hk : condDistrib (last j v) (first j v) (Moving.tangent j c v)
      =ᵐ[(Moving.tangent j c v).map (first j v)]
        pathConditional P B (floorVar q c) (offset j v) := by
    refine condDistrib_ae_eq_of_measure_eq_compProd (κ := condDistrib
      (pathSignal B (floorVar q c) (offset j v)) (rawEndpoint B) (P.prod (gaussianReal 0 1)))
      h1.aemeasurable h2.aemeasurable ?_
    rw [hmarg,compProd_map_condDistrib hx hy]
    exact he
  rw [hgauss] at hk
  refine ⟨hgauss,?_⟩
  filter_upwards [(volume_absolutelyContinuous_pi_gaussian_fin q).ae_le hk,
    brownian_conditional_density hb hi (floorVar_pos hq hc).ne' hρ (offset j v)] with w hw hh
  exact hw.trans hh

#print axioms conditional_spectrum

end Tangent

end
end Landau.Sharp
