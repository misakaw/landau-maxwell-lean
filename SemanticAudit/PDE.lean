module

public import SemanticAudit.Source

@[expose] public section

/-! The divergence form of the classical Cauchy equation with the averaged Maxwell kernel. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

/-- The averaged diffusion tensor and the drift in divergence form. -/
def adiff (h : V d → ℝ) (i j : Fin d) (v : V d) : ℝ :=
  ∫ w, a (v-w) i j * h w

def adrift (h : V d → ℝ) (i : Fin d) (v : V d) : ℝ :=
  ∫ w, (v i - w i) * h w

def flux (h : V d → ℝ) (i : Fin d) (v : V d) : ℝ :=
  (∑ j, adiff h i j v * derivAt j h v) + adrift h i v * h v

def strongOp (h : V d → ℝ) (v : V d) : ℝ :=
  ∑ i, derivAt i (flux h i) v

/-- An alternative way to recognize a solution. Only positive times occur
in the classical regularity and the pointwise PDE. There is no estimate for
entropy or dissipation here. The initial trace is in compact test pairings. -/
structure CauchyPDE (f g : ℝ → V d → ℝ) (f₀ : V d → ℝ) : Prop where
  initial : f 0 =ᵐ[volume] f₀
  slices : ∀ t ∈ Ici (0 : ℝ), Admissible (f t)
  energy_bound : ∀ T : ℝ, 0 ≤ T → BddAbove ((energy ∘ f) '' Icc 0 T)
  trace : ∀ φ : V d → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun t => pairing (f t) φ) (𝓝[>] (0:ℝ)) (𝓝 (pairing f₀ φ))
  space : ∀ t : ℝ, 0 < t → ContDiff ℝ 2 (f t)
  value_cont : ContinuousOn (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set (V d)))
  rate_cont : ContinuousOn (Function.uncurry g) (Ioi (0:ℝ) ×ˢ (univ : Set (V d)))
  rate : ∀ t : ℝ, 0 < t → ∀ x, HasDerivAt (fun u => f u x) (g t x) t
  pde : ∀ t : ℝ, 0 < t → ∀ x, g t x = strongOp (f t) x

end
end Article
