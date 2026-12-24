module

public import SemanticAudit.Benchmark
public import SemanticAudit.Rate
public import SemanticAudit.Identification
public import SemanticAudit.Moving
public import SemanticAudit.Cauchy
public import SemanticAudit.Infinite
public import SemanticAudit.Process
public import SemanticAudit.Direct
public import SemanticAudit.Coordinates
public import SemanticAudit.IntegralChecks
public import SemanticAudit.Realization
public import SemanticAudit.RoughInput
public import SemanticAudit.Equivalence
public import Landau

@[expose] public section

/-! Main comparison theorems. All statements here are closed over the stated data. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

/-- For every positive-mass weak solution, at each positive time, the paper's
classical representatives exist and all give precisely the closed value. -/
theorem positive_values : PositiveValues := by
  intro d hd f₀ f hw hm t ht
  obtain ⟨h,he,hs,hp⟩ := hw.smooth_slice hd hm ht
  refine ⟨⟨h, _, he, ClassicalScore.smooth_score hp hs⟩, ?_⟩
  intro k p hr
  have hv := Represents.value hd (hw.slices _ ht.le) hr
  exact ⟨hv, hv ▸ hw.finite_by_smoothing hd ht⟩

theorem all_classical_values : AllClassicalValues :=
  fun _ hd _ hk _ _ hr => Represents.value hd hk hr

/-- The exponential estimate with a rough input and a classical output. -/
theorem mixed_answer : MixedQuestion := by
  intro d hd f₀ _ hn f hw α _ hα t ht
  have hp := positive_values d hd f₀ f hw (hn.1.symm ▸ zero_lt_one) t ht
  refine ⟨hp.1, fun h p hr => ?_⟩
  rw [(hp.2 h p hr).1]
  exact hw.unit_rate hd hn.1 hα.le ht.le

/-- The bound with the explicit classical integral (1.2) on both sides. -/
theorem classical_answer : ClassicalQuestion := by
  intro d hd f₀ ha hn f hw α _ hα t ht h₀ p₀ h p hr₀ hr
  rw [Represents.value hd (hw.slices _ ht) hr, Represents.value hd ha hr₀]
  exact hw.unit_rate hd hn.1 hα.le ht

/-- Check the earlier theorem with the same definitions. -/
theorem earlier_theorem : EarlierTheorem := by
  intro d hd f₀ _ f hw
  refine ⟨fun _ _ hs hst => hw.monotone hd hs hst, hw.initial_trace hd,
    fun hm => ⟨positive_values d hd f₀ f hw hm, ?_⟩, fun hm _ ht => hw.vacuum hd hm ht⟩
  intro s t hs hst h p k q hr hr'
  rw [Represents.value hd (hw.slices _ (hs.le.trans hst)) hr',
    Represents.value hd (hw.slices _ hs.le) hr]
  exact hw.monotone hd hs.le hst

theorem verified : Benchmark :=
  ⟨answer, mixed_answer, classical_answer, all_masses, positive_values, all_classical_values,
    earlier_theorem, fun _ hd _ hh => well_posed_from_flow hd hh, same_time_equation,
    tabary_answer, tabary_mixed⟩

/-- Both the comparison targets and the direct PDE equivalences. -/
theorem complete : Benchmark ∧ Correspondence := ⟨verified,correspondence⟩

/-- An unpacked target. No proof-library predicate occurs in its statement. -/
theorem no_wait_explicit (d : ℕ) (hd : 2 ≤ d) (f₀ : V d → ℝ) (ha : Admissible f₀)
    (hn : Normalized f₀) (f : ℝ → V d → ℝ) (hw : Weak f f₀)
    (α : ℝ) (hα : 0 < α) (hα' : α < 2) (t : ℝ) (ht : 0 ≤ t) :
    Dcl (f t) ≤ Dcl f₀ * ENNReal.ofReal (Real.exp (-α * t)) :=
  answer d hd f₀ ha hn f hw α hα hα' t ht

/-- The right limit is also valid with the paper's two-particle integrals
for any pointwise choice of classical representatives at positive times. -/
theorem Weak.classical_trace (hw : Weak f f₀) (hd : 2 ≤ d)
    (H : ℝ → V d → ℝ) (P : ℝ → V d → V d)
    (hr : ∀ u, 0 < u → Represents (H u) (P u) (f u)) :
    Tendsto (fun u => classicalD (H u) (P u)) (𝓝[>] (0:ℝ)) (𝓝 (Dcl f₀)) := by
  apply (hw.initial_trace hd).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (Represents.value hd (hw.slices u (le_of_lt hu)) (hr u hu)).symm

/-- Even replacing both closed productions by (1.2), a larger rate fails. -/
theorem classical_counterexample (hd : 2 ≤ d) (ht : 0 < t) {α : ℝ} (hα : 2 < α) :
    ∃ f₀ : V d → ℝ, ∃ f p₀ h p, Admissible f₀ ∧ Normalized f₀ ∧ Weak f f₀ ∧
      ContDiff ℝ ∞ f₀ ∧ ClassicalScore f₀ p₀ ∧ Represents h p (f t) ∧
      0 < classicalD f₀ p₀ ∧ classicalD f₀ p₀ ≠ ⊤ ∧ classicalD h p ≠ ⊤ ∧
      classicalD f₀ p₀ * ENNReal.ofReal (Real.exp (-α*t)) < classicalD h p := by
  obtain ⟨f₀,f,ha,hn,hw,hs,hp,hpos,hfin,hft,hlt⟩ := counterexample hd ht hα
  have hs₀ := ClassicalScore.smooth_score hp hs
  obtain ⟨k,p,hr⟩ := (positive_values d hd f₀ f hw (hn.1.symm ▸ zero_lt_one) t ht).1
  refine ⟨f₀,f,_,k,p,ha,hn,hw,hs,hs₀,hr,?_⟩
  rw [ClassicalScore.equality hd ha hs₀, Represents.value hd (hw.slices _ ht.le) hr]
  exact ⟨hpos,hfin,hft,hlt⟩

/-- Both endpoints evaluated by Tabary (2). Every larger uniform exponent fails,
even for a normalized classical solution and a smooth positive initial datum. -/
theorem pde_counterexample (hd : 2 ≤ d) (ht : 0 < t) {α : ℝ} (hα : 2 < α) :
    ∃ U G : ℝ → V d → ℝ, Admissible (U 0) ∧ Normalized (U 0) ∧ TabaryCauchy U G (U 0) ∧
      ContDiff ℝ ∞ (U 0) ∧ (∀ x, 0 < U 0 x) ∧
      0 < TabaryD (U 0) ∧ TabaryD (U 0) ≠ ⊤ ∧ TabaryD (U t) ≠ ⊤ ∧
      TabaryD (U 0) * ENNReal.ofReal (Real.exp (-α*t)) < TabaryD (U t) := by
  obtain ⟨f₀,f,ha,hn,hw,hs,hp,hpos,hfin,hft,hlt⟩ := counterexample hd ht hα
  obtain ⟨U,G,hc,h₀,_,he⟩ := hw.tabary_version hd hn
  have hi := (hc.pointwise hd (hn.1.symm ▸ zero_lt_one) ht).2.2
  have hx := Dcl_congr (hw.slices _ ht.le) (hc.slices _ ht.le) (he _ ht.le)
  have hd₀ := tabary_direct hd ha hp (ClassicalScore.smooth_score hp hs).logDiff
  refine ⟨U,G,?_⟩
  rw [h₀,hd₀,hi,← hx]
  exact ⟨ha,hn,hc,hs,hp,hpos,hfin,hft,hlt⟩

/-- Infinite initial production and a genuine positive-time solution of (1). -/
theorem pde_infinite_example (hd : 2 ≤ d) :
    ∃ U G : ℝ → V d → ℝ, Admissible (U 0) ∧ Normalized (U 0) ∧ TabaryCauchy U G (U 0) ∧
      Dcl (U 0) = ⊤ ∧ Tendsto (fun t => TabaryD (U t)) (𝓝[>] (0:ℝ)) (𝓝 ⊤) ∧
      ∀ t : ℝ, 0 < t → TabaryD (U t) ≠ ⊤ := by
  obtain ⟨f₀,f,ha,hn,hw,hi,_,_⟩ := normalized_infinite_example hd
  obtain ⟨U,G,hc,h₀,_,_⟩ := hw.tabary_version hd hn
  have hm : 0 < mass f₀ := hn.1.symm ▸ zero_lt_one
  refine ⟨U,G,?_⟩
  rw [h₀]
  exact ⟨ha,hn,hc,hi,by rw [← hi]; exact hc.trace_dissipation hd hm,
    fun _ ht => (hc.pointwise hd hm ht).2.1⟩

/-- The raw log formula on arbitrary discontinuous data would give a false
inequality. The closed value in Definition 2.3 is essential in this example. -/
theorem naive_estimate_false (hd : 2 ≤ d) :
    ∃ U G : ℝ → V d → ℝ, Admissible (U 0) ∧ Normalized (U 0) ∧ TabaryCauchy U G (U 0) ∧
      TabaryD (U 0) = 0 ∧ Dcl (U 0) = ⊤ ∧
      (∀ t : ℝ, 0 < t → TabaryD (U t) ≠ ⊤) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ α : ℝ,
        TabaryD (U 0) * ENNReal.ofReal (Real.exp (-α*t)) < TabaryD (U t) :=
  naive_estimate_false_of_realization same_solutions hd

end
end Article
