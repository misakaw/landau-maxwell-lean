module
public import Sharp.Arc28Posterior
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open AngleMix

namespace Bayes

variable {n : ℕ} {w : Fin n → ℝ} {R T : Fin n → Point2 → ℝ} {S : Fin n → Point2 → Point2}

variable {ρ F : Point2 → ℝ} {σ : Point2 → Point2}

theorem ibp_coordinate (hr : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ F)
    (hs : ∀ j X, D j ρ X = -(ρ X * σ X j))
    (ht : HasGaussianEnvelope ρ) (hsb : ∀ j, HasPolynomialGrowth (fun X => σ X j) 1)
    (hfb : HasPolynomialGrowth F 2) (hdb : ∀ j, HasPolynomialGrowth (D j F) 3)
    (j : Fin 2) :
    Integrable (fun X => ρ X * D j F X) ∧
    Mean volume 0 (fun X => ρ X * D j F X - ρ X * σ X j * F X) := by
  have h₀ := integrable_product_of_envelope_growth ht hfb (hr.mul hf).continuous.aestronglyMeasurable
  have h₁ := integrable_product_of_envelope_growth ht (hdb j)
    (hr.mul (smooth_D j hf)).continuous.aestronglyMeasurable
  have hid : (fun X => ρ X * σ X j * F X) = fun X => -(D j ρ X)*F X := by
    funext X
    rw [hs,neg_neg]
  have h₂ : Integrable (fun X => ρ X * σ X j * F X) := by
    have hm : AEStronglyMeasurable (fun X => ρ X * σ X j * F X) volume := by
      rw [hid]
      exact ((smooth_D j hr).neg.mul hf).continuous.aestronglyMeasurable
    simp only [mul_assoc] at hm ⊢
    exact integrable_product_of_envelope_growth ht ((hsb j).mul hfb) hm
  have hd : (fun X => ρ X * D j F X - ρ X * σ X j * F X) = D j (fun X => ρ X * F X) := by
    funext X
    rw [D_mul j X hr hf,hs]
    ring
  refine ⟨h₁,?_⟩
  have hi : Integrable (D j (fun X => ρ X * F X)) := hd ▸ h₁.sub h₂
  rw [hd]
  exact ⟨hi,(vanish_D j (hr.mul hf) h₀).integral_zero hi⟩

theorem ibp_component (hr : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ F)
    (hs : ∀ j X, D j ρ X = -(ρ X * σ X j))
    (ht : HasGaussianEnvelope ρ) (hsb : ∀ j, HasPolynomialGrowth (fun X => σ X j) 1)
    (hfb : HasPolynomialGrowth F 2) (hdb : ∀ j, HasPolynomialGrowth (D j F) 3)
    (V : Point2) :
    Integrable (fun X => ρ X * dot2 V (grad F X)) ∧
    Mean volume 0 (fun X => ρ X * dot2 V (grad F X) - ρ X * dot2 V (σ X) * F X) := by
  have hh := ibp_coordinate hr hf hs ht hsb hfb hdb
  constructor
  · have hi := ((hh 0).1.const_mul (V 0)).add ((hh 1).1.const_mul (V 1))
    apply hi.congr
    filter_upwards [] with X
    simp only [Pi.add_apply,dot2,Fin.sum_univ_two,grad]
    ring
  have hm := ((hh 0).2.scale (V 0)).add ((hh 1).2.scale (V 1))
  refine (hm.change_value (by ring)).congr (fun X => ?_)
  simp only [dot2,Fin.sum_univ_two,grad]
  ring

#print axioms ibp_coordinate
#print axioms ibp_component

end Bayes

end Arc

end
end Landau.Sharp
