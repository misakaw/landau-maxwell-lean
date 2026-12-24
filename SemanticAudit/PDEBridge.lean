module

public import SemanticAudit.Current
public import SemanticAudit.OpenDynamics
public import SemanticAudit.PairTime
public import SemanticAudit.Direct
public import SemanticAudit.HeatValue

@[expose] public section

/-! From the classical divergence equation to the specified weak formulation. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

variable {u : ℝ → V d → ℝ}

theorem CauchyPDE.from_coefficients (hp : CauchyPDE f u f₀)
    (hA : ∀ t : ℝ, 0 < t → Coefficients (f t)) : Weak f f₀ := by
  refine ⟨hp.initial,hp.slices,hp.jointly,hp.energy_bound,?_,
    fun _ hφ hc _ ht => B_absolute (hp.slices _ ht) hφ hc,?_⟩
  · intro φ hφ hc
    exact hp.pair_cont hφ hc (pair_time hp.value_cont hp.rate_cont hp.rate hφ hc).1
  · intro φ hφ hc η hη
    obtain ⟨hdiff,hg⟩ := pair_time hp.value_cont hp.rate_cont hp.rate hφ.continuous hc
    have he (t : ℝ) (ht : 0 < t) : pairing (u t) φ = B φ (f t) := by
      rw [show u t = strongOp (f t) from funext (hp.pde t ht)]
      exact Spatial.strong_pairing (hA t ht) (hp.slices _ ht.le) (hp.space t ht) hφ hc
    have hh := tests_from_positive (G := fun t => B φ (f t))
      (hp.pair_cont hφ.continuous hc hdiff) (hg.congr (fun t ht => (he t ht).symm))
      (fun t ht => (hdiff t ht).congr_deriv (he t ht)) η ⟨hη.1,hη.2.1,hη.2.2⟩
    exact ⟨hh.integrable,hh.value⟩

theorem op_equality (hd : 2 ≤ d) (hA : Coefficients h) (hs : ContDiff ℝ 1 h)
    (hi : ∀ i v, Integrable (currentTerm h i v)) : landauOp h = strongOp h := by
  have he : current h = flux h := funext fun i => funext fun v =>
    FluxCheck.raw_eq_average hd hA hs i v (hi i v)
  unfold landauOp strongOp
  rw [he]

theorem TabaryCauchy.averaged (hp : TabaryCauchy f u f₀) (hd : 2 ≤ d)
    (hA : ∀ t : ℝ, 0 < t → Coefficients (f t)) : CauchyPDE f u f₀ := by
  refine ⟨hp.initial,hp.slices,hp.energy_bound,hp.trace,hp.space,hp.value_cont,hp.rate_cont,
    hp.rate,?_⟩
  intro t ht x
  rw [hp.pde t ht, op_equality hd (hA t ht) ((hp.space t ht).of_le (by norm_num))
    (hp.flux_integrable t ht)]

/-- With a continuous density at the observation time the formula holds
pointwise for the given representative, with no choice of a smoother version. -/
theorem Weak.direct_value (hw : Weak f f₀) (hd : 2 ≤ d) (hm : 0 < mass f₀)
    (ht : 0 < t) (hc : Continuous (f t)) :
    (∀ x, 0 < f t x) ∧ TabaryD (f t) ≠ ⊤ ∧ TabaryD (f t) = Dcl (f t) := by
  obtain ⟨h,he,hs,hpos⟩ := hw.smooth_slice hd hm ht
  have heq := (Continuous.ae_eq_iff_eq volume hs.continuous hc).mp he
  rw [← heq, (ClassicalScore.smooth_score hpos hs).tabary,
    (ClassicalScore.smooth_score hpos hs).equality hd ((hw.slices _ ht.le).congr he.symm)]
  exact ⟨hpos,by rw [heq]; exact hw.finite_by_smoothing hd ht,rfl⟩

end
end Article
