module

public import Landau.WalkUniform

@[expose] public section

/-! Iteration, synchronous marginals and a discrete Lyapunov estimate. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000


variable {ι X Y : Type*} [Fintype ι] [Nonempty ι]
  [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {F : ℕ → ι → X → X}

noncomputable def run (F : ℕ → ι → X → X) (μ : Measure X) : ℕ → Measure X
  | 0 => μ
  | n+1 => push (F n) (run F μ n)

theorem run_prob [IsProbabilityMeasure μ] (hF : ∀ n i, Measurable (F n i)) (n : ℕ) :
    IsProbabilityMeasure (run F μ n) := by
  induction n with
  | zero => exact ‹IsProbabilityMeasure μ›
  | succ n ih => let _ := ih; exact push_prob (hF n)

omit [Nonempty ι] in
theorem project {G : ℕ → ι → Y → Y} {T : X → Y}
    (hF : ∀ n i, Measurable (F n i)) (hG : ∀ n i, Measurable (G n i))
    (hT : Measurable T) (he : ∀ n i x, T (F n i x) = G n i (T x)) (n : ℕ) :
    (run F μ n).map T = run G (μ.map T) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,run,push_map (hF n) hT,← ih]
    have hh : (fun i => T ∘ F n i) = fun i => G n i ∘ T :=
      funext fun i => funext (he n i)
    rw [hh,push,push]
    exact congrArg (_ • ·) (congrArg Measure.sum
      (funext fun i => (Measure.map_map (hG n i) hT).symm))

theorem uniform_single_le (f : ι → ℝ) (h : ∀ i, 0 ≤ f i) (i : ι) :
    f i ≤ Fintype.card ι * uniform f := by
  rw [uniform,mul_inv_cancel_left₀ (card_pos ι).ne']
  exact Finset.single_le_sum (fun i _ => h i) (Finset.mem_univ i)

theorem cost_step {T : ι → X → X} {V : X → ℝ} {K : ℝ}
    (hT : ∀ i, Measurable (T i)) (hv : Measurable V) (hn : ∀ x, 0 ≤ V x)
    (h : ∀ x, uniform (fun i => V (T i x)) ≤ K * V x) (hi : Integrable V μ) :
    Integrable V (push T μ) ∧ (∫ x, V x ∂push T μ) ≤ K * ∫ x, V x ∂μ := by
  have hj (i : ι) : Integrable (fun x => V (T i x)) μ := by
    refine ((hi.const_mul K).const_mul (Fintype.card ι : ℝ)).mono'
      (hv.comp (hT i)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hn _)]
    exact (uniform_single_le (fun j => V (T j x)) (fun _ => hn _) i).trans
      (mul_le_mul_of_nonneg_left (h x) (card_pos ι).le)
  refine ⟨push_integrable hT hv hj,?_⟩
  rw [integral_push hT hv hj,← integral_const_mul]
  exact integral_mono (integrable_uniform (f := fun i x => V (T i x)) hj)
    (hi.const_mul _) h

theorem run_cost {V : X → ℝ} {K : ℝ} {n : ℕ} (hk : 0 ≤ K)
    (hF : ∀ n i, Measurable (F n i)) (hv : Measurable V) (hn : ∀ x, 0 ≤ V x)
    (h : ∀ j, j < n → ∀ x, uniform (fun i => V (F j i x)) ≤ K * V x)
    (hi : Integrable V μ) :
    Integrable V (run F μ n) ∧ (∫ x, V x ∂run F μ n) ≤ K^n * ∫ x, V x ∂μ := by
  induction n with
  | zero => simpa [run] using hi
  | succ n ih =>
    obtain ⟨hj,hb⟩ := ih fun j hj => h j (by omega)
    have ht := cost_step (hF n) hv hn (h n n.lt_succ_self) hj
    rw [run,pow_succ',mul_assoc]
    exact ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_left hb hk)⟩

theorem growth_pow {C δ T : ℝ} {n : ℕ} (hc : 0 ≤ C) (hδ : 0 ≤ δ)
    (ht : n*δ ≤ T) : (1+C*δ)^n ≤ Real.exp (C*T) := by
  have he : 1+C*δ ≤ Real.exp (C*δ) := by rw [add_comm]; exact Real.add_one_le_exp _
  have hh := pow_le_pow_left₀ (by positivity) he n
  rw [← Real.exp_natCast_mul] at hh
  exact hh.trans (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left ht hc]))

theorem grow {V : X → ℝ} {C δ T : ℝ} {n : ℕ}
    (hc : 0 ≤ C) (hδ : 0 ≤ δ) (ht : n*δ ≤ T)
    (hF : ∀ n i, Measurable (F n i)) (hv : Measurable V) (hn : ∀ x, 0 ≤ V x)
    (h : ∀ j, j < n → ∀ x, uniform (fun i => V (F j i x)) ≤ (1+C*δ) * V x)
    (hi : Integrable V μ) :
    Integrable V (run F μ n) ∧
      (∫ x, V x ∂run F μ n) ≤ Real.exp (C*T) * ∫ x, V x ∂μ := by
  obtain ⟨hj,hb⟩ := run_cost (by positivity) hF hv hn h hi
  exact ⟨hj,hb.trans (mul_le_mul_of_nonneg_right (growth_pow hc hδ ht) (integral_nonneg hn))⟩

end
end Landau.Velocity.Walk
