module

public import SemanticAudit.Tabary

@[expose] public section

/-! Direct PDE input for a further check, expressed without the weak equation. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

/-- The i-th component of the velocity integrand in Tabary (1) and
Jiang et al. (1.1), in the Maxwell case. -/
def currentTerm (h : V d → ℝ) (i : Fin d) (v w : V d) : ℝ :=
  ∑ j, a (v-w) i j * (derivAt j (fun x => h x * h w) v -
    derivAt j (fun y => h v * h y) w)

def current (h : V d → ℝ) (i : Fin d) (v : V d) : ℝ :=
  ∫ w, currentTerm h i v w

def landauOp (h : V d → ℝ) (v : V d) : ℝ :=
  ∑ i, derivAt i (current h i) v

/-- A second, sufficient entrance to the theorem, via the original classical
divergence equation at positive times. No weak equation is assumed. -/
structure TabaryCauchy (f g : ℝ → V d → ℝ) (f₀ : V d → ℝ) : Prop where
  initial : f 0 =ᵐ[volume] f₀
  slices : ∀ t ∈ Ici (0 : ℝ), Admissible (f t)
  energy_bound : ∀ T : ℝ, 0 ≤ T → BddAbove ((energy ∘ f) '' Icc 0 T)
  trace : ∀ φ : V d → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun t => pairing (f t) φ) (𝓝[>] (0:ℝ)) (𝓝 (pairing f₀ φ))
  space : ∀ t : ℝ, 0 < t → ContDiff ℝ 2 (f t)
  value_cont : ContinuousOn (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set (V d)))
  rate_cont : ContinuousOn (Function.uncurry g) (Ioi (0:ℝ) ×ˢ (univ : Set (V d)))
  rate : ∀ t : ℝ, 0 < t → ∀ x, HasDerivAt (fun u => f u x) (g t x) t
  flux_integrable : ∀ t, 0 < t → ∀ i v, Integrable (currentTerm (f t) i v)
  pde : ∀ t : ℝ, 0 < t → ∀ x, g t x = landauOp (f t) x

/-- A direct classical-PDE reading of the no-wait estimate with a possibly
rough initial density. At positive times it asserts positivity, finiteness
and the actual inequality for the given solution itself. -/
def DirectPDEQuestion : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ f₀ : V d → ℝ, Admissible f₀ → Normalized f₀ →
    ∀ f g : ℝ → V d → ℝ, TabaryCauchy f g f₀ →
      ∀ α : ℝ, 0 < α → α < 2 → ∀ t : ℝ, 0 < t →
        (∀ v, 0 < f t v) ∧ TabaryD (f t) ≠ ⊤ ∧
          TabaryD (f t) ≤ Dcl f₀ * ENNReal.ofReal (Real.exp (-α*t))

/-- One pointwise positive classical solution for each normalized input.
The weak solutions are exactly its jointly measurable versions, with null sets
taken separately at every fixed time. -/
def SameSolutions : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ f₀ : V d → ℝ, Admissible f₀ → Normalized f₀ →
    ∃ U G, TabaryCauchy U G f₀ ∧ U 0 = f₀ ∧
      (∀ t : ℝ, 0 < t → ContDiff ℝ ∞ (U t) ∧ (∀ x, 0 < U t x) ∧
        TabaryD (U t) ≠ ⊤ ∧ TabaryD (U t) = Dcl (U t)) ∧
      (∀ f g, TabaryCauchy f g f₀ → ∀ t : ℝ, 0 < t → f t = U t) ∧
      (∀ f, Weak f f₀ ↔
        AEMeasurable (fun p : ℝ × V d => f p.1 p.2)
          (volume.restrict (Ici (0 : ℝ) ×ˢ (univ : Set (V d)))) ∧
          ∀ t : ℝ, 0 ≤ t → f t =ᵐ[volume] U t)

/-- The two directions of the comparison and both readings of the estimate.
An input need not have a pointwise logarithmic derivative. -/
def Correspondence : Prop :=
  SameSolutions ∧ DirectPDEQuestion ∧ (Question ↔ DirectPDEQuestion) ∧
    (Question ↔ TabaryMixed) ∧ (Question ↔ MixedQuestion)

end
end Article
