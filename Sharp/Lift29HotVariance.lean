module
public import Sharp.Lift29HotGlue
public import Sharp.Poly28Form
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat
namespace Hot
open Turn
variable {d n m : ℕ} {x z M p : Space d} {f g : Scalar d} {i j k : Fin d}
  {ν : Curve d} {μ : Measure (Space d)} {t s a b T r P l c v u : ℝ}

variable {M' : ℝ → Space d} {W V : ℝ → Form d} {F : ℝ → Scalar d}

def varianceRate (z : Space d) := 2/order d*∑ i, (z i)^2

theorem quadratic (hd : 2 ≤ d) (hm : ∀ i, 0 ≤ M i)
    (k : Fin d) (z : Space d) (hl : 0 < l) (f : Scalar d) (x : Space d) :
    0 ≤ (1/l)*(2*form M f x) + 2*(2/order d*twist k z f x) + l*varianceRate z := by
  have hq := order_pos hd
  have hh := retain_diagonal hd hm k f x
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    spin_square (k:=-z i) (g:=rot i k f x) hl
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,neg_sq,mul_neg,neg_mul,
    Finset.sum_neg_distrib,mul_assoc] at hs
  have hu := mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_left
    (mul_nonneg (hm k) (sq_nonneg _))) hh) (by positivity : 0 ≤ 2*(1/l))
  have hv := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2/order d)
  unfold varianceRate twist
  simp only [div_eq_mul_inv] at hu hv ⊢
  linarith only [hu,hv]

theorem twice_form (hf : Running M' a b (0 : ℝ → Trial d n) F) (ht : t ∈ Icc a b) :
    Change (M' t) (Icc a b) t (fun s x => F s x ^ 2)
      (fun x => 2*form (M' t) (F t) x) := by
  refine ⟨_,(hf.2 t ht).sq,fun x => ?_⟩
  rw [product_square _ (hf.1 t).smooth x]
  change 2 * F t x * (-Velocity.backward (M' t) (F t) x + 0) + _ = _
  ring

theorem variance_bound (hd : 2 ≤ d) (hm : ∀ i, 0 ≤ M i)
    (k : Fin d) (z : Space d) (hl : 0 < l) (f : Scalar d) [IsProbabilityMeasure μ]
    (hf : Integrable (fun x => 2*form M f x) μ) (hg : Integrable (twist k z f) μ) :
    0 ≤ (1/l)*(∫ x, 2*form M f x ∂μ) +
      2*(2/order d*(∫ x, twist k z f x ∂μ)) + l*varianceRate z := by
  have hh := integral_nonneg (μ:=μ) (f:=fun x => (1/l)*(2*form M f x) +
    2*(2/order d*twist k z f x) + l*varianceRate z) (fun x => quadratic hd hm k z hl f x)
  have hi := hf.const_mul (1/l)
  have hj := (hg.const_mul (2/order d)).const_mul 2
  have hij : Integrable (fun x => (1/l)*(2*form M f x) +
    2*(2/order d*twist k z f x)) μ := hi.add hj
  rw [integral_add hij (integrable_const _),integral_add hi hj,
    integral_const,probReal_univ,one_smul,integral_const_mul (1/l),integral_const_mul (2:ℝ)
      (fun x => 2/order d*twist k z f x),integral_const_mul (2/order d)] at hh
  exact hh

#print axioms quadratic
#print axioms variance_bound

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
