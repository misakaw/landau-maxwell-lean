module
public import Review.DirectPath
public import Sharp.Optimal30Evolution
public import Sharp.Optimal30Physical

@[expose] public section

/- The optimal constant tested on whole solutions of the classical PDE. -/

namespace DirectCheck
open MeasureTheory Set Filter Topology Landau
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

abbrev V (d : ℕ) := Fin d → ℝ
variable {d : ℕ} {t s m C : ℝ} {U G : ℝ → V d → ℝ} {g : V d → ℝ}

def derivativeDifference (h : V d → ℝ) (x y : V d) (i : Fin d) : ℝ :=
  fderiv ℝ (fun z => Real.log (h z * h y)) x (Pi.single i 1) -
    fderiv ℝ (fun z => Real.log (h x * h z)) y (Pi.single i 1)

/-- Log-product formula on the original two velocity variables. -/
def dissipation (h : V d → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1/2) * ∫⁻ p : V d × V d, ENNReal.ofReal
    ((∑ i, ∑ j, (((∑ k, (p.1-p.2) k * (p.1-p.2) k) *
      (if i = j then 1 else 0) - (p.1-p.2) i * (p.1-p.2) j) / ((d:ℝ)-1)) *
        (derivativeDifference h p.1 p.2 i * derivativeDifference h p.1 p.2 j)) *
      h p.1 * h p.2)

theorem log_identity (h : V d → ℝ) : dissipation h = Article.TabaryD h := rfl

/-- Admissibility of the input density alone, in arbitrary coordinates. -/
def initial (g : V d → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ (∀ x, 0 < g x) ∧ (∫ x, g x) = 1 ∧
  (∀ i, (∫ x, g x * x i) = 0) ∧ (∫ x, g x * (∑ i, x i ^ 2)) = d

/-- Every input admits a trajectory satisfying the original pointwise
divergence equation on all of (0,∞). -/
theorem exists_path (hd : 2 ≤ d) (hg : initial g) :
    ∃ U G, Article.TabaryCauchy U G g ∧ U 0 = g ∧
      (∀ t, 0 < t → (∀ x, 0 < U t x) ∧ ContDiff ℝ ∞ (U t) ∧ dissipation (U t) ≠ ⊤) ∧
      ∀ F H, Article.TabaryCauchy F H g → ∀ t, 0 < t → F t = U t := by
  have h : Sharp.Optimal.Data g := hg
  have ha := Article.admissible_iff.mpr (h.admissible hd)
  have hm : 0 < Article.mass g := by rw [Article.mass,hg.2.2.1]; exact zero_lt_one
  obtain ⟨V,W,hp,h₀,hs,hu,_⟩ := correspondence hd ha hm
  exact ⟨V,W,hp,h₀,fun t ht => ⟨(hs t ht).2.1,(hs t ht).1,(hs t ht).2.2.1⟩,hu⟩

/-- Only the classical divergence equation and two-particle integral occur here. -/
def classicalSup (d : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ (U : ℝ → V d → ℝ) (G : ℝ → V d → ℝ) (_ : Article.TabaryCauchy U G (U 0)) (_ : initial (U 0)),
    dissipation (U t)

theorem identity (hd : 2 ≤ d) (hp : Article.TabaryCauchy U G g)
    (hm : 0 < Article.mass g) (ht : 0 < t) :
    dissipation (U t) = Paper.production (U t) :=
  (hp.pointwise hd hm ht).2.2.trans (Article.Dcl_eq (hp.slices _ ht.le))

/-- Equality of the full time histories for each given positive-mass input.
The same solution realizes all the prescribed values. -/
theorem history_iff (hd : 2 ≤ d) (hm : 0 < ∫ x, g x) (z : ℝ → ℝ≥0∞) :
    (∃ f, Paper.Solution f g ∧ ∀ t, 0 < t → Paper.production (f t) = z t) ↔
    (∃ U G, Article.TabaryCauchy U G g ∧ U 0 = g ∧
      ∀ t, 0 < t → dissipation (U t) = z t) := by
  constructor
  · rintro ⟨f,hf,hz⟩
    obtain ⟨F,H,hp,h₀,_,he⟩ := same hd (Article.weak_iff.mpr hf) hm
    exact ⟨F,H,hp,h₀,fun t ht => (he t ht).trans (hz t ht)⟩
  rintro ⟨F,H,hp,_,hz⟩
  exact ⟨F,Article.weak_iff.mp (hp.weak hd),fun _ ht =>
    (identity hd hp hm ht).symm.trans (hz _ ht)⟩

/-- The two ranges of production values are exactly the same at each t > 0. -/
theorem range_eq (hd : 2 ≤ d) (ht : 0 < t) :
    {z | ∃ U G : ℝ → V d → ℝ, Article.TabaryCauchy U G (U 0) ∧ initial (U 0) ∧
        dissipation (U t) = z} =
      {z | ∃ f : ℝ → V d → ℝ, Paper.TwoBeamAudit.testData f ∧
        Paper.production (f t) = z} := by
  ext z
  constructor
  · rintro ⟨F,H,hp,hi,rfl⟩
    have hm : 0 < Article.mass (F 0) := by rw [Article.mass,hi.2.2.1]; exact zero_lt_one
    exact ⟨F,⟨Article.weak_iff.mp (hp.weak hd),hi⟩,(identity hd hp hm ht).symm⟩
  rintro ⟨f,hf,rfl⟩
  have hm : 0 < Article.mass (f 0) := by rw [Article.mass,hf.2.2.2.1]; exact zero_lt_one
  obtain ⟨F,H,hp,h₀,_,he⟩ := same hd (Article.weak_iff.mpr hf.1) hm
  exact ⟨F,H,h₀.symm ▸ hp,h₀.symm ▸ hf.2,he _ ht⟩

theorem slice_eq (hd : 2 ≤ d) (ht : 0 < t) :
    classicalSup d t = Paper.TwoBeamAudit.atTime d t := by
  apply le_antisymm
  · refine iSup_le fun F => iSup_le fun H => iSup_le fun hp =>
      iSup_le fun hi => ?_
    have h : dissipation (F t) ∈
        {z | ∃ U G : ℝ → V d → ℝ, Article.TabaryCauchy U G (U 0) ∧ initial (U 0) ∧
            dissipation (U t) = z} := ⟨F,H,hp,hi,rfl⟩
    rw [range_eq hd ht] at h
    obtain ⟨f,hf,he⟩ := h
    exact le_iSup_of_le f (le_iSup_of_le hf he.symm.le)
  refine iSup_le fun f => iSup_le fun hf => ?_
  have h : Paper.production (f t) ∈
      {z | ∃ f : ℝ → V d → ℝ, Paper.TwoBeamAudit.testData f ∧
        Paper.production (f t) = z} := ⟨f,hf,rfl⟩
  rw [← range_eq hd ht] at h
  obtain ⟨F,H,hp,hi,he⟩ := h
  exact le_iSup_of_le F (le_iSup_of_le H (le_iSup_of_le hp (le_iSup_of_le hi he.symm.le)))

/-- Exact optimal value over classical paths, for the log-product integral. -/
theorem exact_value (hd : 2 ≤ d) :
    (⨆ (t : ℝ) (_ : 0 < t), ENNReal.ofReal (Real.exp (2*t)-1) * classicalSup d t) =
      (d:ℝ≥0∞)+1 := by
  rw [← Sharp.Optimal.exact_value hd]
  unfold Paper.TwoBeamAudit.allTimes
  exact iSup_congr fun t => iSup_congr fun ht => congrArg _ (slice_eq hd ht)

/-- The physical bound for the raw integral with arbitrary mass. -/
theorem physical (hd : 2 ≤ d) (hp : Article.TabaryCauchy U G g)
    (hm : 0 < m) (hg : (∫ x, g x) = m) (hs : 0 ≤ s) (hst : s < t) :
    dissipation (U t) / (ENNReal.ofReal m)^2 ≤
      ENNReal.ofReal (((d:ℝ)+1)/(Real.exp (2*m*(t-s))-1)) := by
  have h₀ : 0 < Article.mass g := by rw [Article.mass,hg]; exact hm
  rw [identity hd hp h₀ (lt_of_le_of_lt hs hst)]
  exact Sharp.Optimal.physical hd (Article.weak_iff.mp (hp.weak hd)) hm hg hs hst

/-- The same optimal constant applies on any open initial interval.
A different smooth input may be used at each time. -/
theorem sharp_iff (hd : 2 ≤ d) {T : ℝ} (hT : 0 < T) :
    (∀ U G : ℝ → V d → ℝ, Article.TabaryCauchy U G (U 0) → initial (U 0) →
      ∀ t ∈ Ioo 0 T, (Real.exp (2*t)-1) * (dissipation (U t)).toReal ≤ C) ↔
        (d:ℝ)+1 ≤ C := by
  constructor
  · intro h
    refine Sharp.Optimal.necessary hd hT ?_
    intro f hf t ht
    have hz : Paper.production (f t) ∈
        {z | ∃ f : ℝ → V d → ℝ, Paper.TwoBeamAudit.testData f ∧
          Paper.production (f t) = z} := ⟨f,hf,rfl⟩
    rw [← range_eq hd ht.1] at hz
    obtain ⟨F,H,hp,hi,he⟩ := hz
    rw [← he]
    exact h F H hp hi t ht
  intro h F H hp hi t ht
  have hm : 0 < Article.mass (F 0) := by rw [Article.mass,hi.2.2.1]; exact zero_lt_one
  rw [identity hd hp hm ht.1]
  obtain ⟨hs,hpos,hu,hmean,he⟩ := hi
  exact ((Sharp.Optimal.least_on_every_interval hd hT).1 F
    (Article.weak_iff.mp (hp.weak hd)) hs hpos hu hmean he t ht).trans h

#print axioms log_identity
#print axioms exists_path
#print axioms identity
#print axioms history_iff
#print axioms range_eq
#print axioms slice_eq
#print axioms exact_value
#print axioms physical
#print axioms sharp_iff

end
end DirectCheck
