module
public import Sharp.TiltMixed28Targets
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace TiltMixed

open Landau.Dynamics Landau.Velocity.Atom

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}


open PlaneBox PlaneHeat AngleMix

variable {p x y D : ℝ} {m n : ℕ} {P A Z : Fin m → ℝ}
    {B : Fin n → Angular} {w U H : Fin n → ℝ}
    {V W : ℝ → Fin n → Fin 2 → ℝ}
    {R : Fin m → ℝ → Fin n → Point2 → ℝ}
    {S : Fin m → ℝ → Fin n → Point2 → Fin 2 → ℝ}
    {T : Fin m → ℝ → Fin n → Point2 → ℝ} {μ₀ : Measure Point2}

def Estimate (x y b K : ℝ) (L : Test → ℝ) : Prop :=
  ∀ c : ℝ, 2*Real.sqrt y*K ≤ y*combine (1-x) x y (Real.sqrt y) b c L

/-- Joint estimate at one pair of interpolation parameters. The
quadratic statistics are required under each Gaussian component,
including the time score variance. -/
theorem estimate_mixture (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : b ∈ Icc (0:ℝ) 1)
    (hd : D ≤ 2-x*y) (hw : ∀ i, 0 ≤ w i) (hl : Labels P A Z D y)
    (hB : RotationData B V W x) (hp : ∀ i, PathBounds (1-x) x y (U i) (H i) (B i))
    (h : ∀ k, ∀ᵐ v ∂μ₀, Positive w (R k x) v)
    (ha : ∀ k, Integrable (firstTerm w (R k) W (S k) x) μ₀)
    (hi : ∀ k, Integrable (secondTerm w (R k) V (S k) (T k) x) μ₀)
    (hj : ∀ k, Integrable (thirdTerm w (R k) V (S k) (T k) x) μ₀)
    (he : ∀ k i, Evaluates μ₀ (R k x i) (fun v => S k x i v 0) (fun v => S k x i v 1)
      (fun v => v 1) (T k x i) ((B i).component x b (A k) (Z k))) :
    Estimate x y b (∑ k, P k * (Z k * mixedScoreValue μ₀ w (R k) V W (S k) (T k) x))
      (listMean w B U H) := by
  intro c
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (control_total hw hp hx hy hb hd (Real.sqrt y) c) hy)
  exact joint_bound hl (Real.sq_sqrt hy) hB b c fun k =>
    expected_bound (h k) hx hB.secondV (Real.sqrt y) (Z k) c (ha k) (hi k) (hj k) (he k)

#print axioms estimate_mixture

end TiltMixed

end
end Landau.Sharp
