module

public import SemanticAudit.Drift
public import SemanticAudit.PDEBridge

@[expose] public section

/-! Positive-time classical solutions imply the original weak formulation and the raw estimate. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

variable {u v : ℝ → V d → ℝ}

/-- The two forms of the operator agree whenever the original flux integral exists. -/
theorem landauOp_eq (hd : 2 ≤ d) (hh : Admissible h) (hs : ContDiff ℝ 1 h)
    (hi : ∀ i v, Integrable (currentTerm h i v)) : landauOp h = strongOp h :=
  op_equality hd (coefficients hd hh) hs hi

theorem CauchyPDE.weak (hp : CauchyPDE f u f₀) (hd : 2 ≤ d) : Weak f f₀ :=
  hp.from_coefficients (fun t ht => coefficients hd (hp.slices t ht.le))

theorem TabaryCauchy.weak (hp : TabaryCauchy f u f₀) (hd : 2 ≤ d) : Weak f f₀ :=
  (hp.averaged hd (fun t ht => coefficients hd (hp.slices t ht.le))).weak hd

theorem TabaryCauchy.pointwise (hp : TabaryCauchy f u f₀) (hd : 2 ≤ d)
    (hm : 0 < mass f₀) (ht : 0 < t) :
    (∀ x, 0 < f t x) ∧ TabaryD (f t) ≠ ⊤ ∧ TabaryD (f t) = Dcl (f t) :=
  (hp.weak hd).direct_value hd hm ht (hp.space _ ht).continuous

/-- The direct implication uses no distributional equation as a hypothesis. -/
theorem TabaryCauchy.no_wait (hp : TabaryCauchy f u f₀) (hd : 2 ≤ d)
    (hu : mass f₀ = 1) (ht : 0 < t) {α : ℝ} (hα : α ≤ 2) :
    TabaryD (f t) ≤ Dcl f₀ * ENNReal.ofReal (Real.exp (-α*t)) := by
  rw [(hp.pointwise hd (hu.symm ▸ zero_lt_one) ht).2.2]
  exact (hp.weak hd).unit_rate hd hu hα ht.le

theorem TabaryCauchy.classical_no_wait (hp : TabaryCauchy f u f₀) (hd : 2 ≤ d)
    (hu : mass f₀ = 1) (ht : 0 < t) {α : ℝ} (hα : α ≤ 2)
    (hpos : ∀ x, 0 < f₀ x) (hlog : Differentiable ℝ (fun x => Real.log (f₀ x))) :
    TabaryD (f t) ≤ TabaryD f₀ * ENNReal.ofReal (Real.exp (-α*t)) := by
  rw [tabary_direct hd (hp.weak hd).input hpos hlog]
  exact hp.no_wait hd hu ht hα

theorem TabaryCauchy.pairwise (hp : TabaryCauchy f u f₀) (hd : 2 ≤ d)
    (hm : 0 < mass f₀) (hs : 0 < s) (hst : s ≤ t) :
    TabaryD (f t) ≤ TabaryD (f s) * ENNReal.ofReal (Real.exp (-2 * mass f₀ * (t-s))) := by
  rw [(hp.pointwise hd hm (hs.trans_le hst)).2.2,(hp.pointwise hd hm hs).2.2]
  exact all_masses _ hd _ _ (hp.weak hd) s t hs.le hst

theorem TabaryCauchy.trace_dissipation (hp : TabaryCauchy f u f₀) (hd : 2 ≤ d)
    (hm : 0 < mass f₀) :
    Tendsto (fun t => TabaryD (f t)) (𝓝[>] (0:ℝ)) (𝓝 (Dcl f₀)) := by
  apply ((hp.weak hd).initial_trace hd).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hp.pointwise hd hm ht).2.2.symm

end
end Article
