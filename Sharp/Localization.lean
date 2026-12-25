module
public import Sharp.Transfer
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

/-- Localization keeps all first and second moments. The cutoff radius
may depend on the approximation index and on the initial probability. -/
def LocalWeights (d : ℕ) : Prop :=
  ∀ μ : Measure (Space d), Standard μ →
  ∃ w : ℕ → Space d → ℝ,
    (∀ n, Measurable (w n) ∧ (∀ x, w n x ∈ Icc (0:ℝ) 2) ∧
      (∃ k : ℕ, ∀ x, (k:ℝ) < ‖x‖ → w n x=0) ∧
      Standard (μ.withDensity (fun x => ENNReal.ofReal (w n x))) ∧
      diffusivity (μ.withDensity (fun x => ENNReal.ofReal (w n x))) = diffusivity μ) ∧
    ∀ x, Tendsto (fun n => w n x) atTop (𝓝 1)

def BoundedStart (μ : Measure (Space d)) : Prop :=
  ∃ k : ℕ, ∀ᵐ x ∂μ, ‖x‖ ≤ (k:ℝ)

theorem bounded_restriction {w : Space d → ℝ}
    (hs : ∃ k : ℕ, ∀ x, (k:ℝ) < ‖x‖ → w x=0) :
    BoundedStart (μ.withDensity (fun x => ENNReal.ofReal (w x))) := by
  obtain ⟨k,hk⟩ := hs
  refine ⟨k,?_⟩
  have hm : MeasurableSet {x : Space d | ¬ ‖x‖ ≤ (k:ℝ)} :=
    (measurableSet_le measurable_norm measurable_const).compl
  rw [ae_iff,withDensity_apply _ hm]
  refine (lintegral_congr_ae (g := fun _ => (0:ℝ≥0∞)) ?_).trans lintegral_zero
  filter_upwards [ae_restrict_mem hm] with x hx
  show ENNReal.ofReal (w x) = 0
  rw [hk x (lt_of_not_ge hx),ENNReal.ofReal_zero]

def ScaledD (ν : Curve d) (t : ℝ) := (Real.exp (2*t)-1)*dissipationAt ν t

/-- The bound transfers within the same covariance class and at one fixed
time. In particular a cap on a nearly singular stratum can be used directly. -/
theorem bounded_transfer [NeZero d] (hd : 2 ≤ d) (ha : LocalWeights d)
    (E : Experiment d) (hv : MomentFlow ν) (ht : 0 < t)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ ρ : Measure (Space d), Standard ρ → BoundedStart ρ →
      diffusivity ρ = diffusivity (ν 0) → ScaledD (E.pathLaw ρ) t ≤ C) : ScaledD ν t ≤ C := by
  obtain ⟨w,hw,hl⟩ := ha (ν 0) (hv.normal 0 le_rfl)
  let ρ n := (ν 0).withDensity (fun x => ENNReal.ofReal (w n x))
  have hρ n : Standard (ρ n) := (hw n).2.2.2.1
  have he n : diffusivity (ρ n) = diffusivity (ν 0) := (hw n).2.2.2.2
  have hx n : MomentFlow (E.pathLaw (ρ n)) ∧ E.pathLaw (ρ n) 0 = ρ n := by
    have := (hρ n).prob
    exact E.velocity_solution (hρ n) hd
  exact transfer_cap hd hv ht (fun n => (hx n).1) (fun n => (hw n).1)
    (fun n => (hw n).2.1) hl (fun n => (hx n).2)
    (fun n => by rw [(hx n).2]; exact he n) hC
    (fun n => h _ (hρ n) (bounded_restriction (hw n).2.2.1) (he n))

def ExperimentCap [NeZero d] (E : Experiment d) : Prop :=
  ∀ μ : Measure (Space d), Standard μ → BoundedStart μ →
    ∀ t, 0 < t → ScaledD (E.pathLaw μ) t ≤ (d:ℝ)+1

theorem realization_iff [NeZero d] (hd : 2 ≤ d) (ha : LocalWeights d)
    (E : Experiment d) : Twin.bestConstant d = (d:ℝ)+1 ↔ ExperimentCap E := by
  rw [measure_iff hd]
  constructor
  · intro h ρ hs _ τ hτ
    have := hs.prob
    obtain ⟨hv,he⟩ := E.velocity_solution hs hd
    exact h _ hv.toNormalizedWeak.toWeak (he.symm ▸ hs.normalized) _ hτ
  intro h ξ hx hn τ hτ
  obtain ⟨P,_,hp,hP⟩ := hn.axes
  have hv := P.standard_path zero_lt_one hx hP
  rw [← (hx.frame_at (static_estimate hd) hn hp hτ).2]
  exact bounded_transfer hd ha E hv hτ (by positivity) fun ρ hs hr _ => h ρ hs hr τ hτ

#print axioms bounded_transfer
#print axioms realization_iff
end
end Landau.Sharp
