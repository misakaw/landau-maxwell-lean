module
public import Sharp.Coupon28Actual
public import Sharp.Beam28Base
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

namespace Turn

variable {k : Fin d} {p : Space d}

theorem cold_le (hd : 2 ≤ d) (hs : Standard μ) (hi : i ≠ k) :
    Velocity.diagonal μ i ≤ order d*diffusivity μ k := by
  have hu := Finset.add_sum_erase Finset.univ (Velocity.diagonal μ) (Finset.mem_univ k)
  rw [hs.trace] at hu
  have he : order d * diffusivity μ k = (d:ℝ) - Velocity.diagonal μ k := by
    have hq := order_pos hd
    unfold diffusivity
    field_simp
  rw [he,← hu]
  exact (Finset.single_le_sum (f:=Velocity.diagonal μ)
      (fun j _ => hs.diag_nonneg j) (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩)).trans
    (le_of_eq (by ring))

theorem cold_lower (hd : 2 ≤ d) (hs : Standard μ)
    (hk : ∀ i, Velocity.diagonal μ i ≤ Velocity.diagonal μ k) (hi : i ≠ k) :
    (d:ℝ) ≤ 2*order d*diffusivity μ i := by
  have hq := order_pos hd
  have hh := cold_le hd hs hi
  rw [diffusivity,mul_div_cancel₀ _ hq.ne'] at hh
  rw [diffusivity,mul_assoc,mul_div_cancel₀ _ hq.ne']
  linarith only [hh,hk i]

theorem cold_gap (hd : 2 ≤ d) (hs : Standard μ) (hi : i ≠ k) (hj : j ≠ k) :
    order d*(diffusivity μ i-diffusivity μ j)^2 ≤
      diffusivity μ k*(Velocity.diagonal μ i+Velocity.diagonal μ j) := by
  have hq := order_pos hd
  apply le_of_mul_le_mul_left _ hq
  have he : order d*(diffusivity μ i-diffusivity μ j) =
      Velocity.diagonal μ j - Velocity.diagonal μ i := by
    unfold diffusivity; field_simp; ring
  have h₁ := mul_le_mul_of_nonneg_left (cold_le hd hs hi) (hs.diag_nonneg i)
  have h₂ := mul_le_mul_of_nonneg_left (cold_le hd hs hj) (hs.diag_nonneg j)
  rw [show order d*(order d*(diffusivity μ i-diffusivity μ j)^2) =
    (order d*(diffusivity μ i-diffusivity μ j))^2 by ring,he]
  linear_combination h₁ + h₂ + 2*mul_nonneg (hs.diag_nonneg i) (hs.diag_nonneg j)

theorem supplement_small (hd : 2 ≤ d) (hs : Standard μ)
    (hk : ∀ i, Velocity.diagonal μ i ≤ Velocity.diagonal μ k)
    (hp : ∀ i, 0 < p i) (hi : i ≠ k) (hj : j ≠ k) :
    supplement μ p i j ≤
      (4*(p j + avg p)*diffusivity μ k / (d:ℝ)) *
        (Velocity.diagonal μ i+Velocity.diagonal μ j) := by
  have hq := order_pos hd
  have h₁ := cold_positive hd hs hk hi
  have ha : 0 ≤ avg p :=
    div_nonneg (Finset.sum_nonneg (fun j _ => (hp j).le)) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (cold_lower hd hs hk hi)
    (sq_nonneg (diffusivity μ i-diffusivity μ j))
  have h₃ := mul_le_mul_of_nonneg_left (cold_gap hd hs hi hj) h₁.le
  have hb : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hw := mul_le_mul_of_nonneg_left (show
      (d:ℝ)*(diffusivity μ i-diffusivity μ j)^2 ≤
      2*(diffusivity μ i*(diffusivity μ k*(Velocity.diagonal μ i+Velocity.diagonal μ j))) by
        linear_combination h₂ + 2*h₃) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
          (add_nonneg (hp j).le ha))
  rw [supplement,div_mul_eq_mul_div,div_le_div_iff₀ h₁ hb]
  linear_combination hw

#print axioms supplement_small

end Turn

end Dual

end
end Landau.Sharp
