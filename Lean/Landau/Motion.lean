module

public import Landau.TimeChange

@[expose] public section

/-! A deterministic start. The short-time analysis below uses a single
motion in a prescribed medium and a deterministic time change of a
second motion. Both live on one space, with possibly different filtrations. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
  {μ : Measure (Space d)} {z : Space d}

def drag (x : Space d) := (-2:ℝ) • x

structure Motion (P : Measure Ω) (μ : Measure (Space d)) (z : Space d) where
  info : Filtration ℝ m
  noise : Axis d → ℝ → Ω → ℝ
  path : ℝ → Ω → Space d
  standard : StandardDrivers P info noise
  adapted : Adapted info path
  eqn : IntegralEquation P drag (physicalK μ) noise path (fun _ => z)
  control : ∀ T, 0 ≤ T → ∃ C, IncrementControl P path C T

namespace Motion

variable [IsProbabilityMeasure P] (X : Motion P μ z)

theorem square (ht : 0 ≤ t) : Square P (X.path t) := by
  obtain ⟨C,hc⟩ := X.control t ht
  exact hc.square X.eqn.measurable ((Square.const z).ae X.eqn.initial.symm) ⟨ht,le_rfl⟩

omit [IsProbabilityMeasure P] in
theorem bounded (T : ℝ) (ht : 0 ≤ T) :
    ∃ M > 0, ∀ s ∈ Icc 0 T, (∫ w, r2 (X.path s w - z) ∂P) ≤ M := by
  obtain ⟨C,hc⟩ := X.control T ht
  have hh := hc.nonneg
  refine ⟨1 + C*T,by positivity,fun s hs => ?_⟩
  have he : (fun w => r2 (X.path s w - z)) =ᵐ[P] fun w => r2 (X.path s w - X.path 0 w) := by
    filter_upwards [X.eqn.initial] with w hw
    rw [hw]
  rw [integral_congr_ae he]
  exact (hc.increments 0 s le_rfl hs.1 hs.2).2.trans (by
    rw [sub_zero]
    exact (mul_le_mul_of_nonneg_left hs.2 hh).trans (le_add_of_nonneg_left zero_le_one))

theorem ito [NeZero d] : ItoSolution P drag (physicalK μ) X.noise X.path (fun _ => z) :=
  X.eqn.separate (Square.const _) measurable_const (physical_rep μ).cont
    (fun i _ => (X.standard.adapted i).measurable) (by unfold drag; fun_prop)
    (a := -2) (fun _ _ => (smul_sub _ _ _).symm) X.control

end Motion

namespace Experiment

variable [NeZero d] {E : Experiment d}

def motion (hc : E.ContinuousPaths) (hb : StandardDrivers E.P E.information E.brown)
    (μ : Measure (Space d)) (z : Space d) : Motion E.P μ z where
  info := E.information
  noise := E.brown
  path := E.path (physicalModel μ z)
  standard := hb
  adapted := E.path_adapted _
  eqn := physical_sde hc μ z
  control := E.path_control _

end Experiment

end
end Landau.Velocity.Walk
