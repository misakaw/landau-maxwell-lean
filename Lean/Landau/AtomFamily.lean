module

public import Landau.AtomScale

@[expose] public section

/-! Frozen coefficients away from a line and the degenerate affine limit on a line. -/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}


def axial (μ : Measure (Space d)) (z : Space d) (h : ℝ) (i j : Fin d) (x : Space d) :=
  if diffusivity μ j = 0 then x i else fromAtom μ z h x i

def scaledSpin (μ : Measure (Space d)) (z : Space d) (h : ℝ) (i j : Fin d) (x : Space d) :=
  axial μ z h i j x • e j - axial μ z h j i x • e i

def scaledDrift (μ : Measure (Space d)) (z : Space d) (h : ℝ) (x : Space d) : Space d :=
  fun i => -2 * (driftScale μ h i * z i + h * x i)

def scaledNoise (μ : Measure (Space d)) (z : Space d) (h : ℝ) :
    Channel d → ℝ → Space d → Space d
  | .inl i, t, _ => (Real.sqrt (2*count d)*Real.sqrt (scaledM μ h t i)) • e i
  | .inr (i,j), _, x => Real.sqrt (count d / order d) • scaledSpin μ z h i j x

variable (μ z)

theorem axial_cont (i j : Fin d) :
    Continuous (fun w : ℝ × Phase d => axial μ z w.1 i j w.2.2) := by
  by_cases hj : diffusivity μ j = 0
  · simp only [axial,hj,ite_true]
    fun_prop
  · simp only [axial,hj,ite_false,fromAtom,stretch,Pi.add_apply]
    fun_prop

@[fun_prop] theorem axial_smooth (h : ℝ) (i j : Fin d) :
    ContDiff ℝ ∞ (axial μ z h i j) := by
  by_cases hj : diffusivity μ j = 0 <;> unfold axial <;> simp only [hj,↓reduceIte] <;> fun_prop

theorem scaledDrift_affine : AffineFamily (fun h _ => scaledDrift μ z h) := by
  constructor
  · unfold scaledDrift
    fun_prop
  · intro h t x y c
    ext i
    simp only [scaledDrift,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    ring

theorem scaledNoise_affine (a : Channel d) : AffineFamily (fun h => scaledNoise μ z h a) := by
  constructor
  · rcases a with i | ⟨i,j⟩
    · simp only [scaledNoise]
      exact (continuous_const.mul ((scaledM_cont μ i).comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).sqrt).smul continuous_const
    · simp only [scaledNoise,scaledSpin]
      have h₁ := axial_cont μ z i j
      have h₂ := axial_cont μ z j i
      fun_prop
  · intro h t x y c
    rcases a with i | ⟨i,j⟩
    · simp [scaledNoise]
    · ext k
      simp only [scaledNoise,scaledSpin,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,axial,fromAtom,
        stretch,Pi.add_apply,Pi.zero_apply]
      split_ifs <;> ring

def localSystem (h : ℝ) : System d where
  drift := scaledDrift μ z h
  noise := scaledNoise μ z h
  drift_smooth := by unfold scaledDrift; fun_prop
  noise_smooth := by
    intro a t
    change ContDiff ℝ ∞ (fun x => scaledNoise μ z h a t x)
    rcases a with i | ⟨i,j⟩ <;> simp only [scaledNoise,scaledSpin] <;> fun_prop
  joint := fun a => (scaledNoise_affine μ z a).joint.comp
    (continuous_const.prodMk continuous_id)

theorem parametric : Parametric (localSystem μ z) :=
  ⟨scaledDrift_affine μ z,scaledNoise_affine μ z⟩

def localLaw [NeZero d] (h : ℝ) := terminal (localSystem μ z h)

instance local_prob [NeZero d] (h : ℝ) : IsProbabilityMeasure (localLaw μ z h) := terminal_prob _

theorem local_moments [NeZero d] :
    ∃ C : ℝ, ∀ h ∈ Icc (0:ℝ) 1, Integrable weight (localLaw μ z h) ∧
      (∫ x, weight x ∂localLaw μ z h) ≤ C := (parametric μ z).moments

theorem local_converges [NeZero d] {φ : Space d → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun h => pairing (localLaw μ z h) φ) (𝓝[>] (0:ℝ))
      (𝓝 (pairing (localLaw μ z 0) φ)) := (parametric μ z).converges hφ hc

end
end Landau.Velocity.Atom
