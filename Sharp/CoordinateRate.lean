module
public import Landau.Evolution
public import Landau.SourceIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000

variable {d : ℕ} {u ut : Space d → ℝ} (w : Channel d → ℝ) (i : Fin d)

def coordinateEnergy (u : Space d → ℝ) (i : Fin d) : Space d → ℝ :=
  fun x => Real.exp (u x) * (D i u x) ^ 2

def coordinateRate (u ut : Space d → ℝ) (i : Fin d) (x : Space d) : ℝ :=
  Real.exp (u x) * (ut x * (D i u x) ^ 2 + 2 * D i u x * D i ut x)

def coordinateLocalSource (w : Channel d → ℝ) (u ut : Space d → ℝ) (i : Fin d) :
    Space d → ℝ := fun x =>
  2 * carré w u (fun y => (D i u y) ^ 2) x +
    laplace w (fun y => (D i u y) ^ 2) x +
    euler (fun y => (D i u y) ^ 2) x -
    2 * D i u x * D i ut x

theorem hasDerivAt_coordinateEnergy {t : ℝ} (U : Path d) (x : Space d)
    (hU : HasDerivAt (fun s => U s x) (ut x) t)
    (hD : HasDerivAt (fun s => D i (U s) x) (D i ut x) t) :
    HasDerivAt (fun s => coordinateEnergy (U s) i x)
      (coordinateRate (U t) ut i x) t := by
  have hpow := hD.pow 2
  have hmul := hU.exp.mul hpow
  convert hmul using 1
  · ext s
    rfl
  · simp [coordinateRate]
    ring_nf

theorem coordinate_local_balance (hu : ContDiff ℝ ∞ u) (x : Space d) :
    coordinateRate u (logRate w u) i x =
      generator w (coordinateEnergy u i) x -
        Real.exp (u x) * coordinateLocalSource w u (logRate w u) i x := by
  have hp : ContDiff ℝ ∞ (fun y => (D i u y) ^ 2) :=
    (smooth_D i hu).pow 2
  have hlap := laplace_exp_mul w x hu hp
  have heu := euler_exp hu x
  have hep := euler_mul (by fun_prop : ContDiff ℝ ∞ (fun y => Real.exp (u y))) hp x
  unfold coordinateRate coordinateEnergy coordinateLocalSource generator logRate
  rw [hlap, hep, heu]
  ring

/-- Integrated pointwise balance, conditional on the two integrability inputs.
This isolates the remaining task of evaluating the local source against the
regularized law. -/
theorem coordinate_rate_mean (hu : ContDiff ℝ ∞ u)
    {A : ℝ}
    (hGen : Mean volume 0 (generator w (coordinateEnergy u i)))
    (hSource : Mean (law u) A (coordinateLocalSource w u (logRate w u) i)) :
    Mean volume (-A) (coordinateRate u (logRate w u) i) := by
  have hm := hGen.sub (hSource.to_volume hu.continuous)
  have he : ∀ x, generator w (coordinateEnergy u i) x -
      Real.exp (u x) * coordinateLocalSource w u (logRate w u) i x =
        coordinateRate u (logRate w u) i x := by
    intro x
    rw [coordinate_local_balance w i hu x]
  refine ⟨hm.integrable.congr (ae_of_all _ he), ?_⟩
  calc
    (∫ x, coordinateRate u (logRate w u) i x) =
        ∫ x, generator w (coordinateEnergy u i) x -
          Real.exp (u x) * coordinateLocalSource w u (logRate w u) i x :=
      integral_congr_ae (ae_of_all _ fun x => (he x).symm)
    _ = 0 - A := hm.value
    _ = -A := by ring

/-- The actual regularized-flow derivative of the one-coordinate energy density. -/
theorem SmoothedFlow.coordinate_energy_derivative
    {a b : ℝ} {M : ℝ → Fin d → ℝ} {U : Path d}
    (h : SmoothedFlow M U a b) (i : Fin d) (x : Space d)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => coordinateEnergy (U s) i x)
      (coordinateRate (U t) (logRate (fieldWeights M t) (U t)) i x) t := by
  exact hasDerivAt_coordinateEnergy (U := U)
    (ut := logRate (fieldWeights M t) (U t)) (i := i) x
    (h.u_deriv x t ht) (h.x_deriv (.inl i) x t ht)

/-- Differentiation of the actual coordinate Fisher information under a local
integrable derivative bound. The domination hypotheses are explicit because
`SmoothedFlow` supplies the pointwise PDE but not a coordinatewise uniform
integrability estimate in time. -/
theorem SmoothedFlow.coordinate_info_derivative_of_dominated
    {a b : ℝ} {M : ℝ → Fin d → ℝ} {U : Path d}
    (h : SmoothedFlow M U a b) (i : Fin d) {t : ℝ} (ht : t ∈ Ioo a b)
    (J : Set ℝ) (hJ : J ∈ 𝓝 t) (hJflow : J ⊆ Ioo a b)
    (bound : Space d → ℝ)
    (hbound : ∀ᵐ x ∂volume, ∀ s ∈ J,
      ‖coordinateRate (U s) (logRate (fieldWeights M s) (U s)) i x‖ ≤ bound x)
    (hbound_int : Integrable bound volume) :
    HasDerivAt (fun s => info (U s) i)
      (∫ x, coordinateRate (U t) (logRate (fieldWeights M t) (U t)) i x) t := by
  let F : ℝ → Space d → ℝ := fun s x => coordinateEnergy (U s) i x
  let F' : ℝ → Space d → ℝ := fun s x =>
    coordinateRate (U s) (logRate (fieldWeights M s) (U s)) i x
  have hFlow (s : ℝ) (hs : s ∈ J) : s ∈ Ioo a b := hJflow hs
  have hFint : Integrable (F t) volume := by
    have hreg := h.prepared t ⟨ht.1.le, ht.2.le⟩
    have hweighted := (law_integrable hreg.smooth).mp (hreg.score i).integrable_sq
    simpa [F, coordinateEnergy, pow_two] using hweighted
  have hFmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume := by
    filter_upwards [hJ] with s hs
    have hu := (h.prepared s ⟨(hFlow s hs).1.le, (hFlow s hs).2.le⟩).smooth
    have hcont : Continuous (F s) := by
      dsimp [F, coordinateEnergy]
      fun_prop
    exact hcont.aestronglyMeasurable
  have hF'meas : AEStronglyMeasurable (F' t) volume := by
    have hu := (h.prepared t ⟨ht.1.le, ht.2.le⟩).smooth
    have hv := smooth_logRate (fieldWeights M t) hu
    have hcont : Continuous (F' t) := by
      dsimp [F', coordinateRate]
      fun_prop
    exact hcont.aestronglyMeasurable
  have hdiff : ∀ᵐ x ∂volume, ∀ s ∈ J, HasDerivAt (F · x) (F' s x) s := by
    filter_upwards with x
    intro s hs
    exact h.coordinate_energy_derivative i x (hFlow s hs)
  have hIntDeriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (x₀ := t) (s := J) (bound := bound) hJ hFmeas hFint hF'meas hbound hbound_int hdiff
  have hEq : (fun s => info (U s) i) =ᶠ[𝓝 t] fun s => ∫ x, F s x := by
    filter_upwards [hJ] with s hs
    have hu := (h.prepared s ⟨(hFlow s hs).1.le, (hFlow s hs).2.le⟩).smooth
    simpa [F, info, energy, bracket, coordinateEnergy, pow_two] using
      (law_integral hu (fun x => D i (U s) x * D i (U s) x))
  exact hIntDeriv.2.congr_of_eventuallyEq hEq

/-- The derivative follows from the pointwise balance once its generator term
and coordinate source have the indicated integral values. -/
theorem SmoothedFlow.coordinate_info_derivative_from_local_means
    {a b : ℝ} {M : ℝ → Fin d → ℝ} {U : Path d}
    (h : SmoothedFlow M U a b) (i : Fin d) {t : ℝ} (ht : t ∈ Ioo a b)
    (J : Set ℝ) (hJ : J ∈ 𝓝 t) (hJflow : J ⊆ Ioo a b)
    (bound : Space d → ℝ)
    (hbound : ∀ᵐ x ∂volume, ∀ s ∈ J,
      ‖coordinateRate (U s) (logRate (fieldWeights M s) (U s)) i x‖ ≤ bound x)
    (hbound_int : Integrable bound volume)
    {A : ℝ}
    (hGen : Mean volume 0 (generator (fieldWeights M t) (coordinateEnergy (U t) i)))
    (hSource : Mean (law (U t)) A
      (coordinateLocalSource (fieldWeights M t) (U t)
        (logRate (fieldWeights M t) (U t)) i)) :
    HasDerivAt (fun s => info (U s) i) (-A) t := by
  have hd := h.coordinate_info_derivative_of_dominated i ht J hJ hJflow bound hbound hbound_int
  have hm := coordinate_rate_mean (fieldWeights M t) i
    (h.prepared t ⟨ht.1.le, ht.2.le⟩).smooth hGen hSource
  rw [hm.value] at hd
  exact hd

#print axioms coordinate_local_balance
#print axioms coordinate_rate_mean
#print axioms SmoothedFlow.coordinate_energy_derivative
#print axioms SmoothedFlow.coordinate_info_derivative_of_dominated
#print axioms SmoothedFlow.coordinate_info_derivative_from_local_means
end
end Landau.Velocity
