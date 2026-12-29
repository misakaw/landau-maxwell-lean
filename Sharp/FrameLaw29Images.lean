module
public import Sharp.FrameLaw29Product
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace FrameLaw
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open March (Readout Grid)
open Flex (Mat)
open scoped Matrix BigOperators
variable {k : Fin d} {n m : ℕ} {p q : Space d → ℝ}
    {f g : Mat d → Space d → ℝ} {A : Mat d} {U V : Readout d}
    {T δ ξ v : ℝ} {G : ℕ → Grid T} {ν : Measure (Space d)}
open Branch (Word)
open Roll (Pair Sign)
open Observation (base hidden)
variable {x : Space d} {a : ℕ → ℝ} {S : ℕ → Readout d} {O : ℕ → Mat d}
variable {μ : Measure (Frame k)}
open Vane (sequence)
open Beryl (undo)

def law (μ : Measure (Frame k)) (ν : Measure (Space d)) :=
  (μ.prod ν).map rotated

theorem continuous_rotated (k : Fin d) : Continuous (rotated (k:=k)) := by
  have ho := continuous_matrix k
  unfold rotated
  fun_prop

theorem left (μ : Measure (Frame k)) (ν : Measure (Space d)) :
    MeasurePreserving rotated (μ.prod ν) (law μ ν) :=
  ⟨(continuous_rotated k).measurable,rfl⟩

theorem right (μ : Measure (Frame k)) [IsProbabilityMeasure μ]
    (ν : Measure (Space d)) [IsProbabilityMeasure ν] :
    MeasurePreserving Prod.snd (μ.prod ν) ν :=
  measurePreserving_snd (μ:=μ) (ν:=ν)

instance (μ : Measure (Frame k)) [IsProbabilityMeasure μ]
    (ν : Measure (Space d)) [IsProbabilityMeasure ν] : IsProbabilityMeasure (law μ ν) :=
  ⟨by rw [law,Measure.map_apply (continuous_rotated k).measurable MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩

theorem moments [IsFiniteMeasure μ] (hν : Chime.Moments ν) :
    Chime.Moments (law μ ν) := by
  intro n p hp
  apply (integrable_map_measure hp.smooth.continuous.aestronglyMeasurable
    (continuous_rotated k).aemeasurable).mpr
  exact (Separated.rotated hp).integrable hν

theorem frame_norm (O : Frame k) (x : Space d) : ‖matrix O *ᵥ x‖ ≤ (d:ℝ)*‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (d:ℝ)*‖x‖)).mpr fun i => ?_
  change ‖∑ j, matrix O i j * x j‖ ≤ _
  calc
    _ ≤ ∑ j, ‖matrix O i j*x j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin d, ‖x‖ := Finset.sum_le_sum fun j _ => by
      rw [norm_mul,Real.norm_eq_abs (matrix O i j)]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (abs_le.mpr ((fixed O).entry i j))).trans (norm_le_pi_norm x j)
    _ = _ := by simp

theorem light [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hν : Lyre.Light ν) :
    Lyre.Light (law μ ν) := by
  obtain ⟨a,ha,hi⟩ := hν
  let b := a/((d:ℝ)+1)
  have hb : 0 < b := by unfold b;positivity
  refine ⟨b,hb,?_⟩
  have hc : Continuous (fun x : Space d => Real.exp (b*‖x‖)) := by fun_prop
  apply (integrable_map_measure hc.aestronglyMeasurable (continuous_rotated k).aemeasurable).mpr
  refine ((right μ ν).integrable_comp_of_integrable hi).mono'
    (hc.comp (continuous_rotated k)).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  change ‖Real.exp (b*‖matrix p.1 *ᵥ p.2‖)‖ ≤ Real.exp (a*‖p.2‖)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  refine (mul_le_mul_of_nonneg_left (frame_norm p.1 p.2) hb.le).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hb.le).trans_eq
    (div_mul_cancel₀ _ (by positivity))

#print axioms moments
#print axioms light

end FrameLaw
end
end Landau.Sharp
