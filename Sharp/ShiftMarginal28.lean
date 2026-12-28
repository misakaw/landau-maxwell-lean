module
public import Sharp.ShiftSum28
public import Sharp.ObservationLaw
public import Sharp.TagRegular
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

def centers (ρ : Measure Ω) (q : ℝ) (Y V : Ω → Space d) (z : ℝ) :=
  ρ.map (place q Y V z)

def field (ρ : Measure Ω) (q : ℝ) (Y V : Ω → Space d) (z : ℝ) :=
  logMix (centers ρ q Y V z) 1 (q^2)

def samples (ρ : Measure Ω) (q : ℝ) (d : ℕ) := ρ.prod (normalNoise d (q^2))

def readout (q : ℝ) (Y V : Ω → Space d) (z : ℝ) :=
  Landau.Sharp.observe (place q Y V z) 1

def rate (q : ℝ) (V : Ω → Space d) (p : Ω × Space d) := q • V p.1

omit [IsProbabilityMeasure ρ] in
theorem Model.centers_preserving (h : Model ρ q Y V) (z : ℝ) :
    MeasurePreserving (Shift.place q Y V z) ρ (centers ρ q Y V z) :=
  ⟨h.place z,rfl⟩

theorem Model.centers_prob (h : Model ρ q Y V) (z : ℝ) :
    IsProbabilityMeasure (centers ρ q Y V z) :=
  by
    constructor
    rw [centers,Measure.map_apply (h.place z) MeasurableSet.univ,Set.preimage_univ,measure_univ]

theorem Model.rate_mem (h : Model ρ q Y V) (i : Fin d) :
    MemLp (fun w => V w i) 2 ρ := by
  obtain ⟨b,_,hB⟩ := h.bounded
  refine MemLp.of_bound ((measurable_pi_apply i).comp h.velocity).aestronglyMeasurable
    (Real.sqrt b) ?_
  filter_upwards [hB] with w hw
  rw [Real.norm_eq_abs]
  exact (Conservation.coordinate_abs_le_sqrt_r2 _ _).trans (Real.sqrt_le_sqrt hw)

theorem Model.centers_second (h : Model ρ q Y V) (hY : ∀ i, MemLp (fun w => Y w i) 2 ρ)
    (z : ℝ) : SecondMoments (centers ρ q Y V z) := by
  constructor
  intro i
  exact (memLp_map_measure_iff (continuous_apply i).aestronglyMeasurable
    (h.place z).aemeasurable).mpr ((hY i).add ((h.rate_mem i).const_mul (q*z)))

theorem Model.readout_law (h : Model ρ q Y V) (z : ℝ) :
    MeasurePreserving (readout q Y V z) (samples ρ q d) (law (field ρ q Y V z)) := by
  have := h.centers_prob z
  exact observe_law (h.centers_preserving z) 1 (sq_pos_of_pos h.pos)

omit [MeasurableSpace Ω] in
theorem readout_sub (q : ℝ) (Y V : Ω → Space d) (a b : ℝ) (p : Ω × Space d) :
    readout q Y V b p - readout q Y V a p = (b-a) • rate q V p := by
  simp only [readout,Landau.Sharp.observe,place,one_smul,rate]
  module

#print axioms Model.readout_law
#print axioms Model.centers_second

end Shift

end
end Landau.Sharp
