module
public import Sharp.PeakCompact28
public import Sharp.MovingProject28
public import Sharp.MovingLimit28
public import Sharp.TagEntropy28Main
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


/-- A point of the closure of the original normalized finite clouds.
The compact coordinates record energy even in labels whose mass vanishes. -/
def Approachable (x : Point m d) : Prop :=
  ∃ B : ℕ → Cloud (Fin m) d, (∀ n, Standard (B n).start) ∧
    Tendsto (fun n => code (B n)) atTop (𝓝 x)

variable {x : Point m d}

theorem Approachable.valid (hx : Approachable x) : Valid x := by
  obtain ⟨B,hB,h⟩ := hx
  exact valid_limit h (fun n => code_valid (hB n))

variable [NeZero d]

def data (x : Point m d) (t : ℝ) : Space d := fun i =>
  if i = 0 then ((d:ℝ)-temp x i)/order d/t else ((d:ℝ)-temp x i)/order d

def source (x : Point m d) (t : ℝ) (k : Fin m) : Measure (Space d) :=
  terminal (Moving.system 0 t (Moving.label 0 t (label x k)) (data x t))

def branch (x : Point m d) (t : ℝ) (k : Fin m) : Measure (Space d) :=
  (source x t k).map (fromAtom (Moving.frame 0) (label x k) t)

/-- The law selected by a compact limit. Even atoms of mass zero can
contribute to the deterministic diffusion coefficients through 'temp'. -/
def lawAt (x : Point m d) (t : ℝ) : Measure (Space d) :=
  ∑ k, ENNReal.ofReal (x.1 k) • branch x t k

instance source_prob (x : Point m d) (t : ℝ) (k : Fin m) :
    IsProbabilityMeasure (source x t k) := by unfold source; infer_instance

instance branch_prob (x : Point m d) (t : ℝ) (k : Fin m) :
    IsProbabilityMeasure (branch x t k) :=
  (Measure.isProbabilityMeasure_map_iff
    (fromAtom_smooth _ _ _).continuous.measurable.aemeasurable).mpr inferInstance

theorem lawAt_prob (hx : Valid x) (t : ℝ) : IsProbabilityMeasure (lawAt x t) := by
  constructor
  rw [lawAt,← Measure.sum_fintype,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hx.nonneg i),hx.total,ENNReal.ofReal_one]

theorem data_code (A : Cloud (Fin m) d) (t : ℝ) :
    data (code A) t = Moving.data 0 t A.start := by
  ext i
  simp only [data,Moving.data,code_temp,diffusivity]

theorem branch_code (hd : 2 ≤ d) (hs : Standard A.start) (ht : 0 < t) (k : Fin m) :
    branch (code A) t k = tagFlow A k t := by
  rw [branch,source,label_code,data_code]
  exact Moving.tag_eq hd hs 0 ht k

theorem lawAt_code (hd : 2 ≤ d) (E : Experiment d) (hs : Standard A.start) (ht : 0 < t) :
    lawAt (code A) t = E.pathLaw A.start t := by
  have hν := E.velocity_solution hs hd
  have hmix := (Cloud.tagged_branches hs hd zero_lt_one).mixture_flow hs hd
  have he : E.pathLaw A.start t = A.combine (fun k => tagFlow A k t) :=
    hν.1.unique hmix.1 (hν.2.trans hmix.2.symm) ht.le
  rw [he,lawAt,Cloud.combine]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [branch_code hd hs ht]
  rfl

#print axioms lawAt_code

end Peak

end
end Landau.Sharp
