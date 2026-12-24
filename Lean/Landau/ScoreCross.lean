module

public import Landau.CostComponents

@[expose] public section

/-! The off-diagonal part of the usual collision integral.  Each term
is a product of L¹ factors.  No fourth moment is needed. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

open Angular

/-- Scores with the mass and momentum integration-by-parts identities. -/
structure ScoreIdentities (μ : Measure (Space d)) (p : VectorField d) : Prop where
  coord : ∀ c, MemLp (fieldComponent p c) 2 μ
  zero : ∀ i, Mean μ 0 (fun x => p x i)
  one : ∀ i j, Mean μ (if i = j then -1 else 0) (fun x => p x i * x j)

def polarized (z v w : Space d) :=
  (1/order d) * half (fun i j => skewField z v i j * skewField z w i j)

theorem tensor_difference (z v w : Space d) :
    tensorForm z (v-w) = tensorForm z v + tensorForm (-z) w - 2 * polarized z v w := by
  have he (i j : Fin d) : skewField z (v-w) i j ^ 2 =
      skewField z v i j ^ 2 + skewField (-z) w i j ^ 2 -
      2 * (skewField z v i j * skewField z w i j) := by
    simp only [skewField,Pi.sub_apply,Pi.neg_apply]
    ring
  simp only [tensor_skew,polarized,half,he,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

namespace ScoreIdentities
variable {p : VectorField d}

theorem spin_zero (h : ScoreIdentities μ p) (i j : Fin d) :
    Mean μ 0 (fun x => skewField x (p x) i j) := by
  refine (((h.one j i).sub (h.one i j)).change_value ?_).congr ?_
  · simp only [eq_comm (a:=j) (b:=i),sub_self]
  · intro x
    unfold skewField
    ring

theorem pair (h : ScoreIdentities μ p) (hs : Standard μ) (i j : Fin d) :
    Mean (μ.prod μ) (if i = j then 0 else 2) (fun z =>
      skewField (z.1-z.2) (p z.1) i j * skewField (z.1-z.2) (p z.2) i j) := by
  let _ := hs.prob
  have hw := h.spin_zero i j
  have ha (k : Fin d) : Mean μ (∫ x, skewField x (p x) i j * x k ∂μ)
      (fun x => skewField x (p x) i j * x k) :=
    ⟨(h.coord (.inr (i,j))).integrable_mul (hs.velocity k),rfl⟩
  have h₁ := (((ha i).product (h.zero j)).sub ((ha j).product (h.zero i))).sub (hw.product hw)
  have h₂ := (((h.one j j).product (h.one i i)).sub
    ((h.one j i).product (h.one j i))).add ((h.zero j).product (ha i))
  have h₃ := (((h.one i i).product (h.one j j)).sub
    ((h.one i j).product (h.one i j))).sub ((h.zero i).product (ha j))
  refine (((h₁.add h₂).add h₃).change_value ?_).congr ?_
  · by_cases he : i = j
    · subst j
      norm_num
    · norm_num [he,Ne.symm he]
  · intro z
    simp only [skewField,Pi.sub_apply]
    ring

theorem cross (h : ScoreIdentities μ p) (hs : Standard μ) (hd : 2 ≤ d) :
    Mean (μ.prod μ) d (fun z => polarized (z.1-z.2) (p z.1) (p z.2)) := by
  have he (i : Fin d) : ∑ j : Fin d, (if i = j then 0 else (2:ℝ)) = 2 * order d := by
    have ht (j : Fin d) : (if i = j then 0 else (2:ℝ)) = 2 - (if i = j then 2 else 0) := by
      split <;> norm_num
    simp only [ht,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,order]
    ring
  refine (((Mean.univ fun i => Mean.univ (h.pair hs i)).div 2).scale (1/order d)).change_value ?_
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hq := (order_pos hd).ne'
  field_simp

end ScoreIdentities


end
end Landau.Velocity
