module

public import SemanticAudit.Tabary
public import SemanticAudit.Identification
public import SemanticAudit.Moving

@[expose] public section

/-! Agreement with the logarithm-of-product formula in Tabary (2). -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

variable {p : V d → V d}

theorem ClassicalScore.pair_eq (hc : ClassicalScore h p) (v w : V d) :
    pairGradient h v w = p v - p w := by
  have he (u z : V d) := Real.log_mul (hc.positive u).ne' (hc.positive z).ne'
  funext i
  simp only [pairGradient,he,Pi.sub_apply,hc.gradient,derivAt,fderiv_add_const,
    fderiv_const_add]

theorem contraction (z x : V d) :
    (∑ i, ∑ j, a z i j * (x i * x j)) = qform z x := by
  simp only [qform, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The log of a product and the difference of the two scores give the same
extended integral, including the normalization factor. -/
theorem ClassicalScore.tabary (hc : ClassicalScore h p) : TabaryD h = classicalD h p := by
  unfold TabaryD classicalD
  apply congrArg (ENNReal.ofReal (1/2) * ·)
  refine lintegral_congr fun z => ?_
  rw [hc.pair_eq, contraction]
  congr 1
  ring

theorem Represents.tabary_value (hd : 2 ≤ d) (hk : Admissible k)
    (hr : Represents h p k) : TabaryD h = Dcl k :=
  hr.2.tabary.trans (Represents.value hd hk hr)

/-- This directly specializes the decay estimate with the definition in (2). -/
theorem tabary_answer : TabaryQuestion := by
  intro d hd f₀ ha hn f hw α _ hα t ht h₀ p₀ h p hr₀ hr
  rw [Represents.tabary_value hd (hw.slices _ ht) hr, Represents.tabary_value hd ha hr₀]
  exact hw.unit_rate hd hn.1 hα.le ht

theorem tabary_mixed : TabaryMixed := by
  intro d hd f₀ _ hn f hw α _ hα t ht
  obtain ⟨h,he,hs,hp⟩ := hw.smooth_slice hd (hn.1.symm ▸ zero_lt_one) ht
  refine ⟨⟨h,_,he,ClassicalScore.smooth_score hp hs⟩,?_⟩
  intro k q hr
  rw [Represents.tabary_value hd (hw.slices _ ht.le) hr]
  exact ⟨hw.finite_positive hd ht, hw.unit_rate hd hn.1 hα.le ht.le⟩

end
end Article
