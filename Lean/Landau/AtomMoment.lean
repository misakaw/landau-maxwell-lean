module

public import Landau.AtomProfile

@[expose] public section

/-! The restricted rescaled densities have a common second moment bound.
The coordinate norm in the definition of the cells loses at most a factor d. -/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

variable {ι : Type*} [Fintype ι]


namespace Cloud
variable (A : Cloud ι d) (i : ι) {f : Space d → ℝ}

theorem test_bound (j : ι) (hh : 0 < h) (x : Space d) :
    ‖A.localTest i h r2 (fromAtom A.start (A.z j) h x)‖ ≤ d * weight x := by
  have hp := weight_pos x
  by_cases hx : fromAtom A.start (A.z j) h x ∈ A.cell h i
  · rw [localTest,indicator_of_mem hx,Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (r2_nonneg _)]
    have hb := A.min_second h hx j
    rw [to_from _ _ hh] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
  rw [localTest,indicator_of_notMem hx,norm_zero]
  positivity

theorem test_meas (h : ℝ) : Measurable (A.localTest i h r2) :=
  (smooth_r2.continuous.comp (toAtom_cont _ _ _)).measurable.indicator (A.cell_meas h i)

variable [NeZero d]

theorem component_test (j : ι) :
    ∃ C : ℝ, ∀ h ∈ Ioc (0:ℝ) 1,
      Integrable (A.localTest i h r2) (component A.start h (A.z j)) ∧
      (∫ v, A.localTest i h r2 v ∂component A.start h (A.z j)) ≤ C := by
  obtain ⟨C,hC⟩ := local_moments A.start (A.z j)
  refine ⟨d*C,fun t ht => ?_⟩
  obtain ⟨hw,hb⟩ := hC t ⟨ht.1.le,ht.2⟩
  have hm := from_embedding A.start (A.z j) ht.1
  rw [component,hm.integrable_map_iff,hm.integral_map]
  constructor
  · exact (hw.const_mul d).mono'
      ((A.test_meas i t).comp hm.measurable).aestronglyMeasurable (ae_of_all _ (A.test_bound i j ht.1))
  · have hh := norm_integral_le_of_norm_le (hw.const_mul (d:ℝ))
      (ae_of_all _ (A.test_bound i j ht.1))
    rw [Real.norm_eq_abs,integral_const_mul] at hh
    exact (le_abs_self _).trans (hh.trans (mul_le_mul_of_nonneg_left hb (by positivity)))

theorem piece_moment :
    ∃ C : ℝ, ∀ h ∈ Ioc (0:ℝ) 1, ∀ f, Density f → densityMeasure f = A.combined h →
      Integrable (fun x => A.piece i h f x * r2 x) ∧
      (∫ x, A.piece i h f x * r2 x) ≤ C := by
  choose C hb using A.component_test i
  refine ⟨∑ j, A.p j * C j,fun u hu g hg he => ?_⟩
  have hm := A.combination_integrable (fun j => (hb j u hu).1)
  have hi := A.piece_integrable i hu.1 hg (φ := r2) (by rw [he]; exact hm)
  refine ⟨hi,?_⟩
  rw [A.piece_pair i hu.1 hg,he,combined,pairing,
    A.integral_combination (fun j => (hb j u hu).1)]
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hb j u hu).2 (A.positive j).le)

end Cloud

end
end Landau.Velocity.Atom
