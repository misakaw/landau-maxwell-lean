module
public import Sharp.PeakReference28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Peak

open Landau.Velocity.Atom Landau.Dynamics

variable {m : ℕ} {A : Cloud (Fin m) d}


variable {x : Point m d}

/-- Add the origin and symmetric pairs to the visible atoms. The added
points supply the missing moments, with room for zero mass labels. -/
abbrev Aug (m : ℕ) := Fin m ⊕ Unit ⊕ (Fin m × Bool)

def factor (x : Point m d) (k : Fin m) :=
  if x.1 k = 0 then 2*(m:ℝ) else (3/2)*(m:ℝ)

def extra (x : Point m d) (k : Fin m) := Real.sqrt (factor x k) • x.2 k

def augWeight (x : Point m d) : Aug m → ℝ :=
  Sum.elim (fun k => x.1 k / 4) (Sum.elim (fun _ => 1/4) (fun _ => 1/(4*(m:ℝ))))

def augLabel (x : Point m d) : Aug m → Space d :=
  Sum.elim (label x) (Sum.elim (fun _ => 0) (fun p =>
    if p.2 then extra x p.1 else -extra x p.1))

def augmented (x : Point m d) := atomic (augWeight x) (augLabel x)

theorem aug_nonneg (hx : Valid x) (j : Aug m) : 0 ≤ augWeight x j := by
  rcases j with k|(_|_)
  · exact div_nonneg (hx.nonneg k) (by norm_num)
  · norm_num [augWeight]
  · simp only [augWeight,Sum.elim_inr]
    positivity

theorem aug_total (hx : Valid x) : ∑ j, augWeight x j = 1 := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast hx.size
  simp only [Fintype.sum_sum_type,augWeight,Sum.elim_inl,Sum.elim_inr,
    ← Finset.sum_div,hx.total,Finset.sum_const,Finset.card_univ,
    Fintype.card_unit,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  field_simp
  ring

theorem integral_augmented (hx : Valid x) (φ : Space d → ℝ) :
    (∫ v, φ v ∂augmented x) =
      (∫ v, φ v ∂origin x)/4 + (φ 0/4 + ∑ k,
        ((1/(4*(m:ℝ))) * φ (extra x k) + (1/(4*(m:ℝ))) * φ (-extra x k))) := by
  rw [augmented,integral_atomic (aug_nonneg hx),origin,integral_atomic hx.nonneg,
    Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,Finset.sum_div]
  simp only [augWeight,augLabel,Sum.elim_inl,Sum.elim_inr]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · simp [div_eq_mul_inv,mul_comm]

theorem aug_center (hx : Valid x) (i : Fin d) : firstMoment (augmented x) i = 0 := by
  rw [firstMoment,integral_augmented hx]
  have hc := center hx i
  unfold firstMoment at hc
  simp [hc]


theorem aug_cov (hx : Valid x) (i j : Fin d) : rawMoment (augmented x) i j = cov x i j := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast hx.size
  have hc := covariance_split hx i j
  unfold rawMoment at hc
  rw [rawMoment,integral_augmented hx,eq_sub_of_add_eq hc]
  simp only [Pi.zero_apply,mul_zero,zero_div,zero_add,Pi.neg_apply,neg_mul_neg]
  unfold cov
  rw [← Finset.sum_sub_distrib,Finset.sum_div,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hh : 0 ≤ factor x k := by unfold factor; split <;> positivity
  have he : extra x k i * extra x k j = factor x k * (x.2 k i * x.2 k j) := by
    simp only [extra,Pi.smul_apply,smul_eq_mul]
    rw [mul_mul_mul_comm,Real.mul_self_sqrt hh]
  rw [he]
  unfold factor
  split <;> field_simp <;> ring

theorem aug_temp (hx : Valid x) (i : Fin d) : diagonal (augmented x) i = temp x i :=
  aug_cov hx i i

theorem aug_standard (hx : Valid x) : Standard (augmented x) := by
  refine ⟨moments_of_weight (atomic_integrable _ _ _),
    atomic_prob (aug_nonneg hx) (aug_total hx) _,aug_center hx,?_,?_⟩
  · intro i j hij
    exact (aug_cov hx i j).trans (hx.diagonal i j hij)
  · simp only [aug_temp hx,hx.trace]

#print axioms aug_standard

end Peak

end
end Landau.Sharp
