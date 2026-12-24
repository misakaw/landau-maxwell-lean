module

public import SemanticAudit.Realization
public import SemanticAudit.Identification
public import SemanticAudit.Decay

@[expose] public section

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {d : ℕ} {f₀ : V d → ℝ}

theorem values_singleton (hd : 2 ≤ d) (ha : Admissible f₀) (hn : Normalized f₀)
    {t : ℝ} (ht : 0 < t) :
    ∃ x : ℝ≥0∞, x ≠ ⊤ ∧
      {x : ℝ≥0∞ | ∃ f : ℝ → V d → ℝ, Weak f f₀ ∧ Dcl (f t) = x} = {x} ∧
      {x : ℝ≥0∞ | ∃ f g : ℝ → V d → ℝ,
        TabaryCauchy f g f₀ ∧ TabaryD (f t) = x} = {x} := by
  obtain ⟨U, G, hC, _, hclass, hTab, hWeak⟩ := same_solutions d hd f₀ ha hn
  let x : ℝ≥0∞ := Dcl (U t)
  have hfinite : x ≠ ⊤ := by
    dsimp [x]
    have hpos := hclass t ht
    rw [← hpos.2.2.2]
    exact hpos.2.2.1
  refine ⟨x, hfinite, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨F, hF, hval⟩
      have hae : F t =ᵐ[volume] U t := (hWeak F).mp hF |>.2 t ht.le
      have hD := Dcl_congr (hF.slices _ ht.le) (hC.slices _ ht.le) hae
      change y = x
      dsimp [x]
      exact (hD.symm.trans hval).symm
    · intro hy
      have hy' : y = x := Set.mem_singleton_iff.mp hy
      subst y
      exact ⟨U, hC.weak hd, rfl⟩
  · ext y
    constructor
    · rintro ⟨F, G', hF, hval⟩
      have heq : TabaryD (F t) = Dcl (U t) := by
        rw [hTab F G' hF t ht, hclass t ht |>.2.2.2]
      change y = x
      dsimp [x]
      exact hval.symm.trans heq
    · intro hy
      have hy' : y = x := Set.mem_singleton_iff.mp hy
      subst y
      refine ⟨U, G, hC, ?_⟩
      exact hclass t ht |>.2.2.2

theorem same_values (hd : 2 ≤ d) (ha : Admissible f₀) (hn : Normalized f₀)
    {t : ℝ} (ht : 0 < t) :
    {x : ℝ≥0∞ | ∃ f : ℝ → V d → ℝ, Weak f f₀ ∧ Dcl (f t) = x} =
      {x : ℝ≥0∞ | ∃ f g : ℝ → V d → ℝ,
        TabaryCauchy f g f₀ ∧ TabaryD (f t) = x} := by
  obtain ⟨_, _, hweak, htabary⟩ := values_singleton hd ha hn ht
  rw [hweak, htabary]

theorem any_relation_iff (hd : 2 ≤ d) (ha : Admissible f₀) (hn : Normalized f₀)
    {t : ℝ} (ht : 0 < t) (R : ℝ≥0∞ → ℝ≥0∞ → Prop) :
    (∀ f : ℝ → V d → ℝ, Weak f f₀ → R (Dcl f₀) (Dcl (f t))) ↔
    (∀ f g : ℝ → V d → ℝ, TabaryCauchy f g f₀ →
      R (Dcl f₀) (TabaryD (f t))) := by
  have he := same_values hd ha hn ht
  constructor
  · intro h f g hf
    have hx : TabaryD (f t) ∈ {x : ℝ≥0∞ | ∃ f : ℝ → V d → ℝ,
        Weak f f₀ ∧ Dcl (f t) = x} := by
      rw [he]
      exact ⟨f,g,hf,rfl⟩
    obtain ⟨u,hu,hu'⟩ := hx
    rw [← hu']
    exact h u hu
  · intro h f hf
    have hx : Dcl (f t) ∈ {x : ℝ≥0∞ | ∃ f g : ℝ → V d → ℝ,
        TabaryCauchy f g f₀ ∧ TabaryD (f t) = x} := by
      rw [← he]
      exact ⟨f,hf,rfl⟩
    obtain ⟨u,g,hu,hu'⟩ := hx
    rw [← hu']
    exact h u g hu

end
end Article
