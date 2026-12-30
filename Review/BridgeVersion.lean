module
public import Sharp.Tangent30Bridge
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Kernel.CompProdEqIff

@[expose] public section

/- The conditional law has a unique weakly continuous version.
It can be selected jointly even when the extra variance vanishes. -/

namespace Landau.Sharp.BridgeSpectrum
open Landau.Velocity Landau.Velocity.Walk MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {q : ℕ}

/-- The spectral probability at an endpoint, without choosing a
representative of a regular conditional distribution. -/
def endpointLaw (c : ℝ≥0) (z w : Space q) : ProbabilityMeasure ℝ :=
  ⟨family q (r2 (w+(2:ℝ) • z)) (r2 w) ∗ gaussianReal 0 c, by
    have := (spectral q).prob (r2 (w+(2:ℝ) • z)) (r2 w)
    infer_instance⟩

/-- Joint weak continuity in the additional variance, shift and endpoint.
The variance is allowed to approach zero. -/
theorem continuous_endpointLaw (q : ℕ) :
    Continuous (fun p : ℝ≥0 × Space q × Space q => endpointLaw p.1 p.2.1 p.2.2) := by
  apply continuous_iff_seqContinuous.mpr
  intro x p hx
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro ξ
  have h : Continuous (fun a : ℝ≥0 × Space q × Space q =>
      charFun (endpointLaw a.1 a.2.1 a.2.2 : Measure ℝ) ξ) := by
    change Continuous (fun a : ℝ≥0 × Space q × Space q =>
      charFun (family q (r2 (a.2.2+(2:ℝ) • a.2.1)) (r2 a.2.2) ∗ gaussianReal 0 a.1) ξ)
    have _hprob : ∀ r l, IsProbabilityMeasure (family q r l) := (spectral q).prob
    simp_rw [charFun_conv, (spectral q).formula, charFun_gaussianReal]
    unfold spectralCost r2
    fun_prop
  exact (h.tendsto p).comp hx

/-- Measurability in the Giry space follows from the open-set inequality
for weak convergence. -/
theorem measurable_endpointLaw (q : ℕ) :
    Measurable (fun p : ℝ≥0 × Space q × Space q =>
      (endpointLaw p.1 p.2.1 p.2.2 : Measure ℝ)) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    BorelSpace.measurable_eq isPiSystem_isOpen ?_
  intro s hs
  apply LowerSemicontinuous.measurable
  refine lowerSemicontinuous_iff_le_liminf.mpr (fun p => ?_)
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    ((continuous_endpointLaw q).tendsto p) hs

def endpointKernel (c : ℝ≥0) (z : Space q) : Kernel (Space q) ℝ where
  toFun w := endpointLaw c z w
  measurable' := (measurable_endpointLaw q).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

instance (c : ℝ≥0) (z : Space q) : IsMarkovKernel (endpointKernel c z) where
  isProbabilityMeasure w := (endpointLaw c z w).property

def kernelLaw (κ : Kernel (Space q) ℝ) [IsMarkovKernel κ] (w : Space q) :
    ProbabilityMeasure ℝ := ⟨κ w, inferInstance⟩

def WeaklyContinuous (κ : Kernel (Space q) ℝ) [IsMarkovKernel κ] : Prop :=
  Continuous (kernelLaw κ)

theorem continuous_kernel (c : ℝ≥0) (z : Space q) : WeaklyContinuous (endpointKernel c z) :=
  (continuous_endpointLaw q).comp
    (show Continuous (fun w : Space q => (c, z, w)) by fun_prop)

/-- Equality almost everywhere for the Gaussian endpoint upgrades to
pointwise equality for continuous versions. -/
theorem unique_kernel {κ η : Kernel (Space q) ℝ} [IsMarkovKernel κ] [IsMarkovKernel η]
    (hκ : WeaklyContinuous κ) (hη : WeaklyContinuous η)
    (h : (Measure.pi (fun _ : Fin q => gaussianReal 0 2)) ⊗ₘ κ =
      (Measure.pi (fun _ : Fin q => gaussianReal 0 2)) ⊗ₘ η) : κ = η := by
  have he := (volume_absolutelyContinuous_pi_gaussian_fin q).ae_le
    (Kernel.ae_eq_of_compProd_eq h)
  have h' : kernelLaw κ = kernelLaw η := by
    apply (Continuous.ae_eq_iff_eq volume hκ hη).mp
    filter_upwards [he] with w hw using ProbabilityMeasure.toMeasure_injective hw
  apply DFunLike.ext
  intro w
  exact congrArg ProbabilityMeasure.toMeasure (congrFun h' w)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin q → ℝ≥0 → Ω → ℝ}

/-- The selected kernel is exactly the pinned mixture at every endpoint,
including zero additional variance. -/
theorem kernel_eq_pinned (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P) (c : ℝ≥0) (z w : Space q) :
    endpointKernel c z w = bridgeMixture P B c z w :=
  (pinned hB hi c z w).symm

/-- The composition product gives the full Brownian joint law. -/
theorem disintegrate_path (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P) (c : ℝ≥0) (z : Space q) :
    pathLaw P B c z =
      (Measure.pi (fun _ : Fin q => gaussianReal 0 2)) ⊗ₘ endpointKernel c z := by
  rw [← rawEndpoint_map hB hi]
  apply (condDistrib_ae_eq_iff_measure_eq_compProd (rawEndpoint_meas hB)
    (pathSignal_meas hB c z) (endpointKernel c z)).mp
  rw [rawEndpoint_map hB hi]
  filter_upwards [path_spectrum_gaussian hB hi c z] with w hw
  exact (sine_iff (spectral q) (r2_nonneg _) (r2_nonneg _) _).mp hw

/-- Among weakly continuous Markov kernels the disintegration property
alone determines every endpoint value. No continuity of the original
regular conditional distribution is assumed. -/
theorem path_iff (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P) (c : ℝ≥0) (z : Space q)
    (κ : Kernel (Space q) ℝ) [IsMarkovKernel κ] :
    (WeaklyContinuous κ ∧ pathLaw P B c z =
      (Measure.pi (fun _ : Fin q => gaussianReal 0 2)) ⊗ₘ κ) ↔
    ∀ w, κ w = bridgeMixture P B c z w := by
  simp_rw [← kernel_eq_pinned hB hi]
  rw [disintegrate_path hB hi]
  constructor
  · rintro ⟨hk, he⟩
    rw [unique_kernel hk (continuous_kernel c z) he.symm]
    exact fun _ => rfl
  intro he
  have h : κ = endpointKernel c z := DFunLike.ext _ _ he
  subst κ
  exact ⟨continuous_kernel _ _,rfl⟩

/-- The same continuous kernel is the unique continuous disintegration
of the normalized tangent law. The Brownian realization follows from
the tangent construction. -/
theorem tangent_iff (hq : 0 < q) {c : ℝ} (hc : 0 ≤ c)
    (j : Fin (q+1)) (v : Space (q+1)) (κ : Kernel (Space q) ℝ) [IsMarkovKernel κ] :
    (WeaklyContinuous κ ∧ (Moving.tangent j c v).map (Tangent.normalize j v 1) =
      (Measure.pi (fun _ : Fin q => gaussianReal 0 2)) ⊗ₘ κ) ↔
    κ = endpointKernel (Tangent.floorVar q c) (Tangent.offset j v) := by
  obtain ⟨B,P,hp,hB,hi,h⟩ := Tangent.path_identification hq hc j v
  rw [h, path_iff hB hi]
  simp_rw [← kernel_eq_pinned hB hi]
  exact ⟨DFunLike.ext _ _,fun he w => DFunLike.congr_fun he w⟩

#print axioms continuous_endpointLaw
#print axioms measurable_endpointLaw
#print axioms continuous_kernel
#print axioms unique_kernel
#print axioms kernel_eq_pinned
#print axioms disintegrate_path
#print axioms path_iff
#print axioms tangent_iff

end
end Landau.Sharp.BridgeSpectrum
