module
public import Sharp.ClockTag
public import Sharp.TagFields
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


open Landau.Velocity.Atom
open scoped Classical

variable {ι : Type*} [Fintype ι] [NeZero d] {E : Experiment d}
  {A : Cloud ι d} {f : World d → ℝ}

theorem tag_atom_ae (E : Experiment d) (A : Cloud ι d) (k : ι) :
    ∀ᵐ p ∂A.atAtom E k, p.2 = A.z k := by
  rw [Cloud.atAtom_eq,ae_map_iff (by fun_prop)
    (show MeasurableSet {p : World d | p.2 = A.z k} from
      measurable_snd (measurableSet_singleton _))]
  exact ae_of_all _ fun _ => rfl

theorem tag_integral {v : ι → ℝ} (h : ∀ k, Mean (A.atAtom E k) (v k) f) :
    Mean (E.P.prod A.start) (∑ k, A.p k * v k) f := by
  rw [Cloud.mixture_space]
  have hi (k : ι) (_ : k ∈ Finset.univ) :
      Integrable f (ENNReal.ofReal (A.p k) • A.atAtom E k) :=
    (h k).integrable.smul_measure ENNReal.ofReal_ne_top
  refine ⟨integrable_finsetSum_measure.mpr hi,?_⟩
  rw [integral_finsetSum_measure hi]
  exact Finset.sum_congr rfl fun k _ => by
    rw [integral_smul_measure,ENNReal.toReal_ofReal (A.positive k).le,smul_eq_mul,(h k).value]

theorem tag_integral_const {v : ℝ} (h : ∀ k, Mean (A.atAtom E k) v f) :
    Mean (E.P.prod A.start) v f := by
  have hm := tag_integral (v := fun _ => v) h
  rwa [← Finset.sum_mul,A.total,one_mul] at hm

theorem tag_mem (h : ∀ k, MemLp f 2 (A.atAtom E k)) :
    MemLp f 2 (E.P.prod A.start) := by
  rw [Cloud.mixture_space]
  suffices ∀ s : Finset ι, MemLp f 2 (∑ k ∈ s, ENNReal.ofReal (A.p k) • A.atAtom E k)
    from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((h i).smul_measure ENNReal.ofReal_ne_top).add_measure ih

/-- Selection depends only on the observed initial label. The default
value outside the finite support is never used in an integral. -/
def tagSelect (A : Cloud ι d) (F : ι → World d → ℝ) (p : World d) :=
  if h : ∃ k, A.z k = p.2 then F h.choose p else 0

theorem tag_select (E : Experiment d) (A : Cloud ι d) (F : ι → World d → ℝ) (k : ι) :
    tagSelect A F =ᵐ[A.atAtom E k] F k := by
  filter_upwards [tag_atom_ae E A k] with p hp
  have he : ∃ i, A.z i = p.2 := ⟨k,hp.symm⟩
  rw [tagSelect,dite_eq_left_of_eq_true (eq_true he),A.distinct (he.choose_spec.trans hp)]

def tagSystem (A : Cloud ι d) (Y : World d → Space d) (u : ι → Space d → ℝ)
    (c : Channel d) := tagSelect A fun k => tagScore Y (u k) c

theorem tag_system_ae (E : Experiment d) (A : Cloud ι d) (Y : World d → Space d)
    (u : ι → Space d → ℝ) (c : Channel d) (k : ι) :
    tagSystem A Y u c =ᵐ[A.atAtom E k] tagScore Y (u k) c :=
  tag_select E A _ k

#print axioms tag_mem
#print axioms tag_select

end
end Landau.Sharp
