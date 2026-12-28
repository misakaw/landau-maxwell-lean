module
public import Sharp.Coupon28Cold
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

variable {k : Fin d} {p M : Space d}

def debit (k : Fin d) (p : Space d) (c : ℝ) (f : Scalar d) (x : Space d) :=
  (1/order d)*∑ i, ∑ j, missing k i j * test p i j (c/2) (rot i j f) x

def extra (k : Fin d) (K : Fin d → Fin d → ℝ → ℝ) (c t : ℝ) :=
  (1/order d)*∑ i, ∑ j, missing k i j * ((c/2)^2 * K i j t)

theorem local_debit (hd : 2 ≤ d) (hm : ∀ i, 0 < M i) (hp : ∀ i, 0 < p i)
    (he : Level k p) (N : Space d) (c u : ℝ) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    debit k p c f x ≤
      work M N p (force (star k) p c) c u f x + bill (star k) M N p c u (vSq x) := by
  apply le_trans _ (keep_work hd hm hp (star_diag k) N c u hf x)
  have hq := order_pos hd
  rw [defect hd k M hf,debit,← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  unfold test
  linear_combination lower hp he c hf x i j

variable {A : Scheme d} {T : ℝ} {K : Fin d → Fin d → ℝ → ℝ}

theorem restrict (h : A.Valid T) (ht : t ≤ T) : A.Valid t where
  dim := h.dim
  mask := h.mask
  initial := h.initial
  matrix := fun s hs => h.matrix s (Icc_subset_Icc_right ht hs)
  positive := fun s hs => h.positive s (Ioc_subset_Ioc_right ht hs)
  weights := fun s hs => h.weights s (Icc_subset_Icc_right ht hs)
  adjoint := fun s hs => h.adjoint s (Icc_subset_Icc_right ht hs)
  clock := fun s hs => h.clock s (Icc_subset_Icc_right ht hs)
  speed := h.speed.mono (Icc_subset_Icc_right ht)

theorem truncate {B : ℝ → ℝ} (h : Account A ν i j T B) (ht : t ≤ T) :
    Account A ν i j t B where
  initial := h.initial
  cont := h.cont.mono (Icc_subset_Icc_right ht)
  rate := fun s hs => h.rate s (Ioo_subset_Ioo_right ht hs)

theorem expenditure (h : A.Valid T) (ht : t ∈ Icc 0 T)
    (hl : Law A.M ν) (hv : ∀ t, 0 ≤ t → IsProbabilityMeasure (ν t))
    (hc : ∀ i j, missing k i j ≠ 0 → Account A ν i j T (K i j)) (hf : Poly n f) (c : ℝ) :
    0 ≤ extra k K c t + ∫ x, debit k (A.p t) c f x ∂ν t := by
  let F := fun i j x => missing k i j * test (A.p t) i j (c/2) (rot i j f) x
  have hr (i j : Fin d) (_ : j ∈ Finset.univ) : Integrable (F i j) (ν t) := by
    have hh : Poly (n*2) (dirichlet (A.p t) (rot i j f)) :=
      Poly.sum (F:=fun l v => (1/A.p t l)*(D l (rot i j f) v)^2) Finset.univ fun l _ =>
        ((((hf.spin i j).dx l).pow 2).smul _)
    have hx := (((hf.spin i j).spin i j).mono (show n ≤ n*2 by omega)).smul (2*(c/2))
    exact (hl.integrable (hh.sub hx) t ht.1).const_mul _
  have hi (i : Fin d) (_ : i ∈ Finset.univ) : Integrable (fun x => ∑ j, F i j x) (ν t) :=
    integrable_finsetSum _ (hr i)
  change 0 ≤ extra k K c t + ∫ x, (1/order d)*∑ i, ∑ j, F i j x ∂ν t
  rw [integral_const_mul,integral_finsetSum _ hi,extra,← mul_add]
  refine mul_nonneg (one_div_pos.mpr (order_pos h.dim)).le ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [integral_finsetSum _ (hr i),← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun j _ => ?_
  unfold F
  rw [integral_const_mul,← mul_add]
  by_cases hm : missing k i j = 0
  · simp [hm]
  have hn : i ≠ j := by rintro rfl; simp [missing,off_diag,star_diag] at hm
  exact mul_nonneg (missing_nonneg k i j)
    (compare (restrict h ht.2) ht.1 hl hv hn (truncate (hc i j hm) ht.2) _ (hf.spin i j))

#print axioms local_debit
#print axioms expenditure

end Turn

end Dual

end
end Landau.Sharp
