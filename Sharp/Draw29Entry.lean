module
public import Sharp.Draw29Matrix
public import Mathlib.Probability.Independence.Integration
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Draw
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open Flex (Mat)
open BeamModel (beta)
open Loom (Row Table Slots atWord applyTo)
open Recursion (Linear basis)
open scoped Matrix BigOperators
variable {k i j : Fin d} {n N : ℕ} {r l b h θ : ℝ}
    {x u z : Space d}
open Increment (State Slot pack view update field drivers number expand)
open Quadrature (law Node weight)
open ProbabilityTheory
open scoped NNReal
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ mΩ} {B : Axis d → ℝ → Ω → ℝ} {s t : ℝ} {Y : Ω → State d}
open Increment (Test linear_state linear_noise actual)
open Loom (power)
variable {A C : Slots (Slot d) n} {g : Grid 1}

/-- The entire vector of increments is first reindexed and then
compared to a scaled standard vector, even when the interval has zero length. -/
theorem sample (hB : StandardDrivers P F B) (hs : 0 ≤ s) (hst : s ≤ t)
    {p : Space (D d) → ℝ} (hc : Continuous p)
    (hp : Poly n (fun y => p (dilate (t-s) y))) :
    Integrable (fun w => p (raw B s t w)) P ∧
      (∫ w, p (raw B s t w) ∂P) =
        ∑ u : Node (D d) n, Quadrature.weight (D d) n u * p (dilate (t-s) u.val) := by
  have hm := ((raw_adapted hB hst).mono (F.le t) le_rfl).aemeasurable (μ:=P)
  have hd : Measurable (dilate (d:=D d) (t-s)) := by unfold dilate;fun_prop
  constructor
  · apply (integrable_map_measure hc.aestronglyMeasurable hm).mp
    rw [raw_law hB hs hst]
    exact (integrable_map_measure hc.aestronglyMeasurable hd.aemeasurable).mpr
      (Quadrature.integrable hp)
  rw [← integral_map hm hc.aestronglyMeasurable,raw_law hB hs hst,
    integral_map hd.aemeasurable hc.aestronglyMeasurable,Quadrature.integral_law]
  exact (Quadrature.integrate n (by omega) hp).symm

theorem power_law (hB : StandardDrivers P F B) (hs : 0 ≤ s) (hst : s ≤ t)
    (k : Fin d) (b l : ℝ) (z : Space d) (A C : Slots (Slot d) n) :
    Integrable (fun w => power n (mat k b l z s 1 (raw B s t w)) A C) P ∧
      (∫ w, power n (mat k b l z s 1 (raw B s t w)) A C ∂P) =
        ∑ u : Node (D d) n, Quadrature.weight (D d) n u *
          power n (mat k b l z s (Real.sqrt (t-s)) u.val) A C := by
  have hh := sample hB hs hst (n:=n)
    (power_poly k b l z s 1 A C).smooth.continuous
    (by simp only [mat_dilate]; exact power_poly k b l z s _ A C)
  simpa only [mat_dilate] using hh

def KnownMoments (P : Measure Ω) (Y : Ω → State d) : Prop :=
  ∀ n, ∀ A : Slots (Slot d) n, Integrable (fun w => atWord n (Y w) A) P

theorem KnownMoments.test (hm : KnownMoments P Y) {f : State d → ℝ} (hf : Test f) :
    Integrable (fun w => f (Y w)) P := by
  induction hf with
  | word a => exact hm _ a
  | plus _ _ hi hj => exact hi.add hj
  | left c _ hi => exact hi.const_mul c

theorem product (hB : StandardDrivers P F B) (hs : 0 ≤ s) (hst : s ≤ t)
    (hy : Measurable[F s] Y) (hm : KnownMoments P Y)
    (k : Fin d) (b l : ℝ) (z : Space d) (A C : Slots (Slot d) n) :
    Integrable (fun w => power n (mat k b l z s 1 (raw B s t w)) A C * atWord n (Y w) C) P ∧
      (∫ w, power n (mat k b l z s 1 (raw B s t w)) A C * atWord n (Y w) C ∂P) =
        (∑ u : Node (D d) n, Quadrature.weight (D d) n u *
          power n (mat k b l z s (Real.sqrt (t-s)) u.val) A C) *
            ∫ w, atWord n (Y w) C ∂P := by
  obtain ⟨hr,he⟩ := power_law hB hs hst k b l z A C
  have hi := (independent hB hs hst hy).symm.comp
    (power_poly k b l z s 1 A C).smooth.continuous.measurable
    (Test.word C).cont.measurable
  rw [← he]
  exact ⟨hi.integrable_mul hr (hm n C),
    hi.integral_mul_eq_mul_integral hr.aestronglyMeasurable (hm n C).aestronglyMeasurable⟩

#print axioms sample
#print axioms power_law
#print axioms product

end Draw
end
end Landau.Sharp
