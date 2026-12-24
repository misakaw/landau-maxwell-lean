module

public import Landau.WalkEquation

@[expose] public section

/-! The exact covariance of the finite noise for the Maxwell generator.
Both orientations of every pair are included, also the zero diagonal fields. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000



variable {d : ℕ} {M : ℝ → Fin d → ℝ} {t : ℝ}

def count (d : ℕ) := (Fintype.card (Channel d) : ℝ)
def spinVec (i j : Fin d) (x : Space d) := x i • e j - x j • e i

def maxwellNoise (M : ℝ → Fin d → ℝ) : Channel d → ℝ → Space d → Space d
  | .inl i, t, _ => (Real.sqrt (2*count d)*Real.sqrt (M t i)) • e i
  | .inr (i,j), _, x => Real.sqrt (count d / order d) • spinVec i j x

def maxwellSystem (M : ℝ → Fin d → ℝ) (hM : ∀ i, Continuous (fun t => M t i)) : System d where
  drift x := (-2:ℝ) • x
  noise := maxwellNoise M
  drift_smooth := by fun_prop
  noise_smooth := by
    intro a t
    change ContDiff ℝ ∞ (fun x => maxwellNoise M a t x)
    rcases a with i | ⟨i,j⟩ <;> simp only [maxwellNoise,spinVec] <;> fun_prop
  joint := by
    rintro (i | ⟨i,j⟩)
    · simp only [maxwellNoise]
      exact (continuous_const.mul ((hM i).comp continuous_fst).sqrt).smul continuous_const
    · simp only [maxwellNoise,spinVec]
      fun_prop

theorem count_nonneg (d : ℕ) : 0 ≤ count d := by unfold count; positivity
theorem count_pos (d : ℕ) [NeZero d] : 0 < count d := card_pos (Channel d)

theorem spin_product (x : Space d) (i j : Fin d) :
    (∑ k, ∑ l, (spinVec k l x) i * (spinVec k l x) j) =
      2 * ((if i = j then r2 x else 0) - x i*x j) := by
  have he (k l : Fin d) :
      (spinVec k l x) i * (spinVec k l x) j =
      ((x k)^2 * e l i * e l j - x k*x l * e k j * e l i) +
      ((x l)^2 * e k i * e k j - x l*x k * e l j * e k i) := by
    simp only [spinVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  simp_rw [he]
  rw [Finset.sum_congr rfl (fun k _ => Finset.sum_add_distrib),Finset.sum_add_distrib,
    Finset.sum_comm (f := fun k l => (x l)^2 * e k i * e k j - x l*x k * e l j * e k i)]
  simp only [e,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  by_cases hij : i = j
  · subst j
    simp [r2]
    ring
  · simp [hij,Ne.symm hij]
    ring

theorem noise_covariance (hd : 2 ≤ d) (h : Allowed (M t)) (x : Space d) (i j : Fin d) :
    (∑ a, maxwellNoise M a t x i * maxwellNoise M a t x j) =
    2 * count d * (tensor x i j + if i = j then M t i else 0) := by
  have hc := count_nonneg d
  have hq := order_pos hd
  have hx (k : Fin d) :
      maxwellNoise M (.inl k) t x i * maxwellNoise M (.inl k) t x j =
      2*count d * M t k * e k i * e k j := by
    simp only [maxwellNoise,Pi.smul_apply,smul_eq_mul]
    rw [show ∀ a b c d : ℝ, a*b*c*(a*b*d) = a^2*b^2*c*d by intros; ring,
      Real.sq_sqrt (by positivity),Real.sq_sqrt (h.nonneg k)]
  have hy (k l : Fin d) :
      maxwellNoise M (.inr (k,l)) t x i * maxwellNoise M (.inr (k,l)) t x j =
      count d / order d * (spinVec k l x i * spinVec k l x j) := by
    simp only [maxwellNoise,Pi.smul_apply,smul_eq_mul]
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (by positivity)]
  rw [channels]
  simp_rw [hx,hy,← Finset.mul_sum]
  rw [spin_product]
  simp only [e,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,tensor]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    ring
  · simp only [hij,Ne.symm hij,ite_false]
    ring

end
end Landau.Velocity.Walk
