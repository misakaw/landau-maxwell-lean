module

public import Landau.AtomLift

@[expose] public section

/-! Finitely supported initial velocity laws. -/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

variable {ι : Type*} [Fintype ι]


structure Cloud (ι : Type*) [Fintype ι] (d : ℕ) where
  z : ι → Space d
  p : ι → ℝ
  distinct : Function.Injective z
  positive : ∀ i, 0 < p i
  total : ∑ i, p i = 1

namespace Cloud
variable (A : Cloud ι d) {m : ι → Measure (Space d)}

def combine (A : Cloud ι d) (m : ι → Measure (Space d)) :=
  ∑ i, ENNReal.ofReal (A.p i) • m i

def start (A : Cloud ι d) := A.combine (fun i => Measure.dirac (A.z i))

theorem apply_combination (m : ι → Measure (Space d)) {E : Set (Space d)} (he : MeasurableSet E) :
    A.combine m E = ∑ i, ENNReal.ofReal (A.p i) * m i E := by
  rw [combine,← Measure.sum_fintype,Measure.sum_apply _ he,tsum_fintype]
  simp only [smul_apply,smul_eq_mul]

instance probability (m : ι → Measure (Space d)) [∀ i, IsProbabilityMeasure (m i)] :
    IsProbabilityMeasure (A.combine m) := by
  constructor
  rw [A.apply_combination _ MeasurableSet.univ]
  simp only [measure_univ,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (A.positive i).le),A.total,ENNReal.ofReal_one]

instance start_prob : IsProbabilityMeasure A.start := A.probability _

theorem map_combination (m : ι → Measure (Space d)) {f : Space d → Space d}
    (hf : Measurable f) :
    (A.combine m).map f = A.combine (fun i => (m i).map f) := by
  rw [combine,combine,← Measure.sum_fintype,Measure.map_sum hf.aemeasurable,Measure.sum_fintype]
  exact Finset.sum_congr rfl fun _ _ => Measure.map_smul _ hf.aemeasurable

theorem combination_integrable {φ : Space d → ℝ} (hi : ∀ i, Integrable φ (m i)) :
    Integrable φ (A.combine m) := by
  rw [combine,integrable_finsetSum_measure]
  exact fun i _ => (hi i).smul_measure ENNReal.ofReal_ne_top

theorem integral_combination {φ : Space d → ℝ} (hi : ∀ i, Integrable φ (m i)) :
    (∫ x, φ x ∂A.combine m) = ∑ i, A.p i * ∫ x, φ x ∂m i := by
  rw [combine,integral_finsetSum_measure (μ := fun i => ENNReal.ofReal (A.p i) • m i)
    (fun i _ => (hi i).smul_measure ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_smul_measure,ENNReal.toReal_ofReal (A.positive i).le,smul_eq_mul]

theorem integral_start (φ : Space d → ℝ) : (∫ x, φ x ∂A.start) = ∑ i, A.p i * φ (A.z i) := by
  rw [start,A.integral_combination (fun _ => integrable_dirac eNorm_lt_top)]
  simp only [integral_dirac]

theorem start_second : SecondMoments A.start := by
  exact moments_of_weight (A.combination_integrable (fun _ => integrable_dirac eNorm_lt_top))

theorem diagonal_start (i : Fin d) : diagonal A.start i = ∑ k, A.p k * (A.z k i)^2 :=
  (A.start_second.mean_second i).value.symm.trans (A.integral_start _)

theorem coord_vanish (i : Fin d) (hi : diagonal A.start i = 0) (k : ι) :
    A.z k i = 0 := by
  rw [A.diagonal_start,Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => mul_nonneg (A.positive a).le (sq_nonneg _))] at hi
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (hi k (Finset.mem_univ _))).resolve_left
    (A.positive k).ne')

end Cloud

theorem axis_variance (hs : Standard μ) (hd : 2 ≤ d) {i j : Fin d}
    (hij : i ≠ j) (hj : diffusivity μ j = 0) :
    diagonal μ i = 0 ∧ diffusivity μ i ≠ 0 := by
  have hq := order_pos hd
  have hz := ((div_eq_zero_iff.mp hj).resolve_right hq.ne')
  have hb := Finset.sum_le_sum_of_subset_of_nonneg (f := diagonal μ)
    (Finset.subset_univ ({i,j} : Finset (Fin d))) (fun k _ _ => hs.diag_nonneg k)
  rw [Finset.sum_pair hij,hs.trace] at hb
  have hi := le_antisymm (by linarith only [hb,hz]) (hs.diag_nonneg i)
  refine ⟨hi,?_⟩
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [diffusivity,hi,sub_zero]
  exact (div_pos hp hq).ne'

theorem Cloud.compatible {A : Cloud ι d} (hs : Standard A.start) (hd : 2 ≤ d) (k : ι) :
    Compatible A.start (A.z k) := by
  intro i j hij hj
  obtain ⟨h₁,h₂⟩ := axis_variance hs hd hij hj
  exact ⟨A.coord_vanish i h₁ k,h₂⟩

end
end Landau.Velocity.Atom
