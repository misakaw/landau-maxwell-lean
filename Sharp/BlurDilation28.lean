module
public import Sharp.BlurSweep28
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


theorem side_section_mem (E : Experiment d) (A : Cloud ι d) (hd : 2 ≤ d)
    (hr : Standard ρ) (ht : 0 < t) (hb : 0 < b) (j : Fin d) (k : ι) (i : Fin d) :
    MemLp (fun p => side E ρ t j p i) 2 (sectionLaw E A k b) := by
  have hf : MeasurePreserving Prod.fst (A.atAtom E k) E.P := by
    refine ⟨measurable_fst,?_⟩
    rw [A.atAtom_eq E k, Measure.map_map measurable_fst (by fun_prop)]
    exact Measure.map_id
  have hg := hf.comp (section_fst E A k hb)
  have hm := (Shift.fixed_side_response_mem E hd hr (Shift.off j (A.z k)) t ht i).comp_measurePreserving hg
  refine hm.ae_eq ?_
  filter_upwards [pin E A k hb] with p hp
  simp only [Function.comp_apply,side,Shift.sideResponse,hp]

variable (H : Interpolation ρ A.start a δ)
include H

theorem Interpolation.dilation (E : Experiment d)
    (hδ : 0 < δ) (ht : 0 < t) (ht' : t ≤ 1/2) (j : Fin d) :
    deriv (Shift.cloudEnergy A j t) 1 = -pair E A (δ*scale t)
      (output E ρ a t) (tagLogKernel A 0 t) (side E ρ t j) := by
  have hf := H.family E hδ ht (Shift.actual_logs H.dim H.input ht)
  rw [hf.pair (side_section_mem E A H.dim H.ref ht hf.1 j)]
  have hc := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
    (Shift.dilation_diff H.dim H.input ht ht' j (A.z k) zero_le_one).hasDerivAt.const_mul
      (A.p k))
  unfold Shift.cloudEnergy
  rw [hc.deriv]
  simp_rw [H.sweep_score E _ hδ ht ht' j,mul_neg,Finset.sum_neg_distrib]

#print axioms Interpolation.dilation

end Blur

end
end Landau.Sharp
