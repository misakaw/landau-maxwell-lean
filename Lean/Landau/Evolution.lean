module

public import Landau.Prepared
public import Landau.DynamicsCore

@[expose] public section

/-!
# Balance (21) for a smoothed solution

Spatial derivatives and the time equation are pointwise. The hypotheses
below deliberately do not include (20), (21), absolute continuity of the
entropy production, its time derivative, or an L² estimate on two rotations.
-/

namespace Landau.Velocity

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

abbrev Path (d : ℕ) := ℝ → Space d → ℝ
def order (d : ℕ) : ℝ := (d:ℝ)-1

theorem order_pos {d : ℕ} (hd : 2 ≤ d) : 0 < order d := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  unfold order
  linarith

variable {d : ℕ} (M : ℝ → Fin d → ℝ) (U : Path d)

def fieldWeights (t : ℝ) := weights (M t) (order d)
def energyDensity (z : Phase d) := localEnergy (fieldWeights M z.1) (U z.1) z.2
def timeDensity (z : Phase d) :=
  energyRate (fieldWeights M z.1) (slide (driftRate (M z.1) (order d)))
    (U z.1) (logRate (fieldWeights M z.1) (U z.1)) z.2
def gainDensity (z : Phase d) :=
  Real.exp (U z.1 z.2) * finiteSource (M z.1) (order d) (U z.1) z.2
def lossDensity (z : Phase d) :=
  Real.exp (U z.1 z.2) * angularSource (order d) (U z.1) z.2
def along (t : ℝ) := production (U t) (M t) (order d)
def rate (t : ℝ) := phi (U t) (M t) (order d)

structure SmoothedFlow (M : ℝ → Fin d → ℝ) (U : Path d) (a b : ℝ) : Prop where
  dim : 2 ≤ d
  probability : ∀ t ∈ Icc a b, IsProbabilityMeasure (law (U t))
  trace : ∀ t ∈ Icc a b, ∑ i, temp (U t) i = (d:ℝ)
  prepared : ∀ t ∈ Icc a b, Prepared (U t)
  diffusion_eq : ∀ t ∈ Icc a b, M t = diffusion (U t)
  m_cont : ∀ i, ContinuousOn (fun t => M t i) (Icc a b)
  m_deriv : ∀ i t, t ∈ Ioo a b →
    HasDerivAt (fun s => M s i) (driftRate (M t) (order d) i) t
  u_deriv : ∀ x t, t ∈ Ioo a b →
    HasDerivAt (fun s => U s x) (logRate (fieldWeights M t) (U t) x) t
  x_deriv : ∀ c x t, t ∈ Ioo a b →
    HasDerivAt (fun s => X c (U s) x) (X c (logRate (fieldWeights M t) (U t)) x) t
  e_cont : ContinuousOn (energyDensity M U) (window a b)
  r_cont : ContinuousOn (timeDensity M U) (window a b)
  b_cont : ContinuousOn (gainDensity M U) (window a b)
  z_cont : ContinuousOn (lossDensity U) (window a b)
  e_int : Integrable (energyDensity M U) (slab a b)
  b_int : Integrable (gainDensity M U) (slab a b)

namespace SmoothedFlow
variable {a b : ℝ} {M U} (h : SmoothedFlow M U a b)
include h

theorem coefficients : Coefficients M a b := by
  refine ⟨h.m_cont,?_,?_⟩
  · intro t ht i
    let _ := h.probability t ht
    rw [h.diffusion_eq t ht]
    exact ((h.prepared t ht).diffusion_pos h.dim (h.trace t ht) i).le
  · intro t ht
    rw [h.diffusion_eq t ht]
    exact Regular.diffusion_sum h.dim (h.trace t ht)

theorem weights_derivative (c : Channel d) (t : ℝ) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => fieldWeights M s c)
      (slide (driftRate (M t) (order d)) c) t := by
  rcases c with i|⟨i,j⟩
  · exact h.m_deriv i t ht
  · exact hasDerivAt_const _ _

theorem mean_energy_at {t : ℝ} (ht : t ∈ Icc a b) :
    Mean volume (fisher (U t) (M t) (order d)) (fun x => energyDensity M U (t,x)) :=
  (h.prepared t ht).mean_localEnergy _ _

theorem transport :
    Transport M (order d) (energyDensity M U) (timeDensity M U)
      (gainDensity M U) (lossDensity U) a b := by
  refine ⟨h.coefficients,h.e_cont,h.r_cont,h.b_cont,h.z_cont,?_,?_,?_,?_,
    fun _ ht => (h.mean_energy_at ht).integrable,h.e_int,h.b_int⟩
  · intro t ht
    have hu := (h.prepared t ht).smooth
    exact hu.exp.mul (smooth_gamma (fieldWeights M t) hu)
  · intro x t ht
    exact hasDerivAt_localEnergy (slide (driftRate (M t) (order d))) x
      (fieldWeights M) U (logRate (fieldWeights M t) (U t))
      (fun c => h.weights_derivative c t ht) (h.u_deriv x t ht) (fun c => h.x_deriv c x t ht)
  · exact fun t ht x => local_balance _ _ x (h.prepared t ht).smooth
  · exact fun z => mul_nonneg (Real.exp_pos _).le (angularSource_nonneg _ _ _)

theorem regular_ae (hab : a ≤ b) : ∀ᵐ t ∂volume.restrict (Icc a b), Regular (U t) := by
  filter_upwards [(h.transport.loss_integrable hab).prod_right_ae,
    ae_restrict_mem measurableSet_Icc] with t hi ht
  exact (h.prepared t ht).upgrade (order_pos h.dim) hi

theorem source_rate (hab : a ≤ b) :
    (fun t => ∫ x, gainDensity M U (t,x) - lossDensity U (t,x)) =ᵐ[volume.restrict (Icc a b)]
      rate M U := by
  filter_upwards [h.regular_ae hab,ae_restrict_mem measurableSet_Icc] with t hr ht
  let _ := h.probability t ht
  have hs := (hr.mean_source (M t) (order d) (h.coefficients.trace t ht) (order_pos h.dim) rfl).value
  simp_rw [fun x => source_split (M t) (order d) x hr.smooth,mul_sub] at hs
  exact hs

theorem rate_integrable (hab : a ≤ b) : IntegrableOn (rate M U) (Icc a b) := by
  exact (h.b_int.sub (h.transport.loss_integrable hab)).integral_prod_left.congr
    (h.source_rate hab)

theorem balance {s : ℝ} (hs : s ∈ Icc a b) :
    along M U s - along M U a = ∫ t in a..s, rate M U t := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr (hs.1.trans hs.2)
  have h₀ := (h.transport.restrict_right hs.2).balance_time hs.1
  rw [(h.mean_energy_at hs).value,(h.mean_energy_at ha).value] at h₀
  rw [intervalIntegral.integral_of_le hs.1,← integral_Icc_eq_integral_Ioc,
    ← integral_congr_ae ((h.source_rate (hs.1.trans hs.2)).filter_mono
      (ae_mono (Measure.restrict_mono (Icc_subset_Icc_right hs.2) le_rfl))),← h₀]
  unfold along production
  ring

theorem nonneg {s : ℝ} (hs : s ∈ Icc a b) : 0 ≤ along M U s := by
  let _ := h.probability s hs
  unfold along
  rw [h.diffusion_eq s hs]
  exact (h.prepared s hs).production_nonneg h.dim (h.trace s hs)

end SmoothedFlow
end
end Landau.Velocity
