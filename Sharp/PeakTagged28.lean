module
public import Sharp.PeakEnvelope28
public import Sharp.PeakPhysical28
public import Sharp.PeakWeak28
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


variable [NeZero d] {x : Point m d}

theorem branch_zero (x : Point m d) (k : Fin m) :
    branch x 0 k = Measure.dirac (label x k) := by
  have he : fromAtom (Moving.frame 0) (label x k) 0 = fun _ => label x k :=
    funext (fromAtom_at_zero _ _)
  simp [branch,he,Measure.map_const]

theorem initial (x : Point m d) : lawAt x 0 = origin x := by
  simp only [lawAt,origin,atomic,branch_zero]

/-- A single normalized auxiliary cloud realizes all the limiting
branches simultaneously, at every nonnegative time. -/
theorem common_cloud (hd : 2 ≤ d) (hx : Valid x) :
    ∃ (s : Finset (Space d)) (C : Cloud (↥s) d) (f : Fin m → ↥s),
      Standard C.start ∧ prescribed C.start = prescribed (reference x) ∧
      ∀ t, 0 ≤ t → ∀ k, branch x t k = tagFlow C (f k) t := by
  obtain ⟨s,C,hC,hdg,hc⟩ := envelope hx
  choose f hf using hc
  refine ⟨s,C,f,hC,?_,?_⟩
  · ext t i
    simp only [prescribed,diffusivity,hdg,ref_temp hx]
  · intro t ht k
    rcases ht.eq_or_lt with h|h
    · subst t
      have he : tagFlow C (f k) 0 = Measure.dirac (C.z (f k)) :=
        (Cloud.tagged_branches hC hd zero_lt_one (f k)).2
      rw [branch_zero,he,hf]
    · have hw : data x t = Moving.data 0 t C.start := by
        ext i
        simp only [data,Moving.data,diffusivity,hdg]
      rw [branch,source,hw,← hf,Moving.tag_eq hd hC 0 h]

theorem integral_lawAt (hx : Valid x) (t : ℝ) {φ : Space d → ℝ}
    (hi : ∀ k, Integrable φ (branch x t k)) :
    (∫ v, φ v ∂lawAt x t) = ∑ k, x.1 k * ∫ v, φ v ∂branch x t k := by
  rw [lawAt,integral_finsetSum_measure
    (μ := fun i => ENNReal.ofReal (x.1 i) • branch x t i)
    (fun i _ => (hi i).smul_measure ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_smul_measure,ENNReal.toReal_ofReal (hx.nonneg i),smul_eq_mul]

#print axioms common_cloud

end Peak

end
end Landau.Sharp
