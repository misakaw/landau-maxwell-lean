module

public import Landau.AtomMatrix

@[expose] public section

/-! A measurable nearest-point partition in the rescaled coordinates.
Ties are broken using a fixed enumeration of the finite set. -/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

variable {ι : Type*} [Fintype ι]


namespace Cloud

def score (A : Cloud ι d) (h : ℝ) (i : ι) (v : Space d) := ‖toAtom A.start (A.z i) h v‖

def cell (A : Cloud ι d) (h : ℝ) (i : ι) :=
  {v : Space d | ∀ j, A.score h i v ≤ A.score h j v ∧
    (A.score h i v = A.score h j v → Fintype.equivFin ι i ≤ Fintype.equivFin ι j)}

def region (A : Cloud ι d) (h : ℝ) (i : ι) :=
  fromAtom A.start (A.z i) h ⁻¹' A.cell h i

variable (A : Cloud ι d) (h : ℝ)

theorem nonempty (A : Cloud ι d) : Nonempty ι := by
  by_contra! he
  have he' := A.total
  simp [Finset.univ_eq_empty] at he'

@[fun_prop] theorem score_cont (i : ι) : Continuous (A.score h i) :=
  (toAtom_cont _ _ _).norm

theorem cell_meas (i : ι) : MeasurableSet (A.cell h i) := by
  unfold cell
  rw [ofPred_forall]
  refine MeasurableSet.iInter (fun j => ?_)
  rw [ofPred_and]
  refine (measurableSet_le (A.score_cont h i).measurable (A.score_cont h j).measurable).inter ?_
  by_cases hij : Fintype.equivFin ι i ≤ Fintype.equivFin ι j
  · simp [hij]
  · simp only [hij,imp_false]
    exact (isClosed_eq (A.score_cont h i) (A.score_cont h j)).measurableSet.compl

theorem region_meas (i : ι) : MeasurableSet (A.region h i) :=
  (A.cell_meas h i).preimage (fromAtom_smooth _ _ _).continuous.measurable

theorem cell_exists (v : Space d) : ∃ i : ι, v ∈ A.cell h i := by
  have : Nonempty ι := A.nonempty
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ (fun i => A.score h i v)
    Finset.univ_nonempty
  let s := Finset.univ.filter (fun i => A.score h i v = A.score h k v)
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image s (Fintype.equivFin ι)
    (show s.Nonempty from ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩)
  have he := (Finset.mem_filter.mp hi).2
  exact ⟨i,fun j => ⟨he.trans_le (hk j (Finset.mem_univ _)),fun hj =>
    hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.symm.trans he⟩)⟩⟩

theorem cell_unique {v : Space d} {i j : ι} (hi : v ∈ A.cell h i) (hj : v ∈ A.cell h j) :
    i = j := by
  have he := le_antisymm (hi j).1 (hj i).1
  exact (Fintype.equivFin ι).injective (le_antisymm ((hi j).2 he) ((hj i).2 he.symm))

theorem partition (v : Space d) (f : Space d → ℝ) :
    ∑ i, (A.cell h i).indicator f v = f v := by
  obtain ⟨i,hi⟩ := A.cell_exists h v
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),indicator_of_mem hi]
  exact fun j _ hji => indicator_of_notMem (fun hj => hji (A.cell_unique h hj hi)) _

theorem integral_partition {f : Space d → ℝ} (hi : Integrable f) :
    (∑ i, ∫ v, (A.cell h i).indicator f v) = ∫ v, f v := by
  rw [← integral_finsetSum _ (fun i _ => hi.indicator (A.cell_meas h i))]
  exact integral_congr_ae (ae_of_all _ fun v => A.partition h v f)

theorem min_second {i : ι} {v : Space d} (hi : v ∈ A.cell h i) (j : ι) :
    r2 (toAtom A.start (A.z i) h v) ≤ d * r2 (toAtom A.start (A.z j) h v) :=
  (r2_norm _).trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) (hi j).1 2).trans (norm_sq _)) (by positivity))

end Cloud

end
end Landau.Velocity.Atom
