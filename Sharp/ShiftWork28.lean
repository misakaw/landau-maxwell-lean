module
public import Sharp.ShiftIdentify28
public import Sharp.SpeedLimit
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom


variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {Y V : Ω → Space d} {q : ℝ}

theorem Model.work (h : Model ρ q Y V) (hY : ∀ i, MemLp (fun w => Y w i) 2 ρ)
    (z : ℝ) :
    workPair (samples ρ q d) (field ρ q Y V z) (readout q Y V z) (rate q V) =
      (total ρ q Y V z).val := by
  have hs := sq_pos_of_pos h.pos
  have := h.centers_prob z
  have := normalNoise_prob d hs
  have hp : Prepared (field ρ q Y V z) := (h.centers_second hY z).prepared_mix_general 1 hs
  have hfst : MeasurePreserving Prod.fst (samples ρ q d) ρ := measurePreserving_fst
  refine Finset.sum_congr rfl fun i _ => ?_
  let G := D i (field ρ q Y V z)
  let F := fun w => q*V w i
  have hv : MemLp (fun p : Ω × Space d => F p.1) 2 (samples ρ q d) :=
    ((h.rate_mem i).const_mul q).comp_measurePreserving hfst
  have hu : MemLp (fun p => G (readout q Y V z p)) 2 (samples ρ q d) :=
    (hp.score i).comp_measurePreserving (h.readout_law z)
  let a := ∫ p, G (readout q Y V z p)*F p.1 ∂samples ρ q d
  have hm : Mean (samples ρ q d) a
      (fun p => F p.1 * G (readout q Y V z p)) := by
    refine ⟨hv.integrable_mul hu,integral_congr_ae (ae_of_all _ fun p => ?_)⟩
    exact mul_comm _ _
  have hc := weighted_observation (F := F) (G := G) (h.place z) 1 hs hm
  exact (hc.congr (g := fun x => (component ρ q Y V i z x).val)
    fun x => (h.component_eq i z x).symm).value.symm

theorem Model.continuous_total (h : Model ρ q Y V) :
    Continuous (fun z => (total ρ q Y V z).val) :=
  continuous_iff_continuousAt.mpr fun z => (h.total_regular z).1.continuousAt

#print axioms Model.work

end Shift

end
end Landau.Sharp
