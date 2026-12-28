module
public import Sharp.BlurNoise28
public import Sharp.BlurResidual28
public import Sharp.TagResidual
public import Sharp.ShiftAbsorbed28
public import Sharp.WorkProduction28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur

open Landau.Dynamics Landau.Velocity.Atom

variable {x y z : Space d} {α β q δ : ℝ}

variable [NeZero d] {E : Experiment d} {ρ : Measure (Space d)}
    {V : World d → Space d} {ι : Type*} [Fintype ι] {A : Cloud ι d}
    {u : ι → Space d → ℝ} {i j : Fin d}


abbrev Sample (d : ℕ) := World d × Space d

def space (E : Experiment d) (μ : Measure (Space d)) (b : ℝ) :=
  (E.P.prod μ).prod (normalNoise d b)

def sectionLaw (E : Experiment d) (A : Cloud ι d) (k : ι) (b : ℝ) :=
  (A.atAtom E k).prod (normalNoise d b)

theorem prob (E : Experiment d) (hs : Standard μ) (hb : 0 < b) :
    IsProbabilityMeasure (space E μ b) := by
  have := hs.prob
  have := normalNoise_prob d hb
  unfold space
  infer_instance

theorem section_prob (E : Experiment d) (A : Cloud ι d) (k : ι) (hb : 0 < b) :
    IsProbabilityMeasure (sectionLaw E A k b) := by
  have := clock_atAtom_prob E A k
  have := normalNoise_prob d hb
  unfold sectionLaw
  infer_instance

theorem section_fst (E : Experiment d) (A : Cloud ι d) (k : ι) (hb : 0 < b) :
    MeasurePreserving Prod.fst (sectionLaw E A k b) (A.atAtom E k) := by
  have := clock_atAtom_prob E A k
  have := normalNoise_prob d hb
  exact measurePreserving_fst

theorem sample_fst (E : Experiment d) (hs : Standard μ) (hb : 0 < b) :
    MeasurePreserving Prod.fst (space E μ b) (E.P.prod μ) := by
  have := hs.prob
  have := normalNoise_prob d hb
  exact measurePreserving_fst

theorem mixture (E : Experiment d) (A : Cloud ι d) (hb : 0 < b) :
    space E A.start b = ∑ k, ENNReal.ofReal (A.p k) • sectionLaw E A k b := by
  have := normalNoise_prob d hb
  rw [space,Cloud.mixture_space,← Measure.sum_fintype,Measure.prod_sum_left,Measure.sum_fintype]
  exact Finset.sum_congr rfl fun k _ => Measure.prod_smul_left _

theorem average_sample {v : ι → ℝ} {f : Sample d → ℝ} (hb : 0 < b)
    (h : ∀ k, Mean (sectionLaw E A k b) (v k) f) :
    Mean (space E A.start b) (∑ k, A.p k * v k) f := by
  rw [mixture E A hb]
  have hi (k : ι) (_ : k ∈ Finset.univ) :
      Integrable f (ENNReal.ofReal (A.p k) • sectionLaw E A k b) :=
    (h k).integrable.smul_measure ENNReal.ofReal_ne_top
  refine ⟨integrable_finsetSum_measure.mpr hi,?_⟩
  rw [integral_finsetSum_measure hi]
  exact Finset.sum_congr rfl fun k _ => by
    rw [integral_smul_measure,ENNReal.toReal_ofReal (A.positive k).le,smul_eq_mul,(h k).value]

theorem average_const {v : ℝ} {f : Sample d → ℝ} (hb : 0 < b)
    (h : ∀ k, Mean (sectionLaw E A k b) v f) :
    Mean (space E A.start b) v f := by
  have hm := average_sample (v := fun _ => v) hb h
  rwa [← Finset.sum_mul,A.total,one_mul] at hm

theorem sample_mem {f : Sample d → ℝ} (hb : 0 < b)
    (h : ∀ k, MemLp f 2 (sectionLaw E A k b)) :
    MemLp f 2 (space E A.start b) := by
  rw [mixture E A hb]
  classical
  suffices ∀ s : Finset ι, MemLp f 2 (∑ k ∈ s, ENNReal.ofReal (A.p k) • sectionLaw E A k b)
    from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((h i).smul_measure ENNReal.ofReal_ne_top).add_measure ih

#print axioms average_sample
#print axioms sample_mem

end Blur

end
end Landau.Sharp
