module
public import Sharp.TriEntropy28Fees
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

open Landau.Dynamics Landau.Velocity.Atom Landau.Velocity.Walk
open Landau.Angular Landau.Sharp.Dual Landau.Sharp.Dual.Prompt
open TriMoment TriMoment.Rotation
variable {ι : Type} [Fintype ι] {A : Cloud ι 3} {μ : Measure (Space 3)}
variable {s t l δ η : ℝ}

variable {p : ι → ℝ} {v : ι → Tag} {u ε : ℝ}

open TriMoment.Angular (angle)
variable {N : ℕ} {z q Q : ℝ}

theorem square_sum {f a b : ι → ℝ} (hw : ∀ i, 0 ≤ p i)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hf : ∀ i, (f i)^2 ≤ a i*b i) :
    (∑ i, p i*f i)^2 ≤ (∑ i, p i*a i)*(∑ i, p i*b i) := by
  let x (i : ι) := Real.sqrt (p i*a i)
  let y (i : ι) := Real.sqrt (p i*b i)
  have hx (i : ι) : (x i)^2 = p i*a i := Real.sq_sqrt (mul_nonneg (hw i) (ha i))
  have hy (i : ι) : (y i)^2 = p i*b i := Real.sq_sqrt (mul_nonneg (hw i) (hb i))
  have hh : |∑ i, p i*f i| ≤ ∑ i, x i*y i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [sq_abs,mul_pow,mul_pow,hx,hy]
    exact (mul_le_mul_of_nonneg_left (hf i) (sq_nonneg (p i))).trans_eq (by ring)
  have ht := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  simp only [hx,hy] at ht
  rw [← sq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hh) |>.mpr hh).trans ht

theorem Data.quadratic {f a b : ι → ℝ} {x y : ℝ} (h : Data p v t s l η)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hf : ∀ i, (f i)^2 ≤ a i*b i)
    (hx : ∑ i, p i*a i ≤ x) (hy : ∑ i, p i*b i ≤ y) :
    (∑ i, p i*f i)^2 ≤ x*y :=
  (square_sum h.wt ha hb hf).trans (mul_le_mul hx hy
    (Finset.sum_nonneg (fun i _ => mul_nonneg (h.wt i) (hb i)))
    ((Finset.sum_nonneg (fun i _ => mul_nonneg (h.wt i) (ha i))).trans hx))

theorem Data.linear_square {f a : ι → ℝ} {x y : ℝ} (h : Data p v t s l η)
    (ha : ∀ i, 0 ≤ a i) (hy : 0 ≤ y) (hf : ∀ i, (f i)^2 ≤ a i*(y*(v i).L))
    (hx : ∑ i, p i*a i ≤ x) : (∑ i, p i*f i)^2 ≤ x*(y*l) :=
  h.quadratic ha (fun i => mul_nonneg hy (v i).L_nonneg) hf hx (h.mixed_sum _).le

theorem Data.absolute_sum {f : ι → ℝ} {b : ℝ} (h : Data p v t s l η)
    (hf : ∀ i, |f i| ≤ b) : |∑ i, p i*f i| ≤ b := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← h.constant_sum b]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (h.wt i)]
  exact mul_le_mul_of_nonneg_left (hf i) (h.wt i)

theorem Data.fixed_square {f a : ι → ℝ} {x y : ℝ} (h : Data p v t s l η)
    (ha : ∀ i, 0 ≤ a i) (hy : 0 ≤ y) (hf : ∀ i, (2*f i)^2 ≤ y*a i)
    (hx : ∑ i, p i*a i ≤ x) : (2*∑ i, p i*f i)^2 ≤ y*x := by
  rw [Finset.mul_sum]
  simp only [mul_left_comm (2:ℝ) (p _)]
  exact h.quadratic (fun _ => hy) ha hf (h.constant_sum _).le hx

#print axioms Data.fixed_square
#print axioms Data.linear_square

end TriEntropy
end
end Landau.Sharp
