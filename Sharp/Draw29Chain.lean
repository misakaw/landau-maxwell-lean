module
public import Sharp.Draw29Step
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

theorem cont_update (k : Fin d) (b l : ℝ) (z : Space d) (s : ℝ) :
    Continuous (fun p : Space (D d) × State d =>
      update k b l z s 1 (drivers k p.1) p.2) := by
  refine continuous_pi fun i => ?_
  cases i with
  | none => simp only [update,Increment.field,Pi.add_apply,one_smul,pack];fun_prop
  | some a =>
    cases a <;>
      simp only [update,Increment.field,Pi.add_apply,one_smul,pack,Increment.turn,
        Increment.heat,view,drivers,dotProduct] <;> fun_prop

theorem advance_adapted (hB : StandardDrivers P F B) (hst : s ≤ t)
    (hy : Measurable[F s] Y) (k : Fin d) (b l : ℝ) (z : Space d) :
    Measurable[F t] (advance k b l z s t B Y) :=
  (cont_update k b l z s).measurable.comp
    ((raw_adapted hB hst).prodMk (hy.mono (F.mono hst) le_rfl))

def chain (k : Fin d) (b l : ℝ) (z x : Space d) (B : Axis d → ℝ → Ω → ℝ)
    (g : Grid 1) : ℕ → Ω → State d
  | 0 => fun _ => pack 1 0 x
  | i+1 => advance k b l z (g.time i) (g.time (i+1)) B (chain k b l z x B g i)

def run (P : Measure Ω) (k : Fin d) (b l : ℝ) (z x : Space d)
    (B : Axis d → ℝ → Ω → ℝ) (g : Grid 1) (N : ℕ) : Increment.Functional d :=
  fun f => ∫ w, f (chain k b l z x B g N w) ∂P

variable [IsProbabilityMeasure P]

theorem data (hB : StandardDrivers P F B) (k : Fin d) (b l : ℝ) (z x : Space d)
    (hi : N ≤ g.size) :
    Measurable[F (g.time N)] (chain k b l z x B g N) ∧
      KnownMoments P (chain k b l z x B g N) := by
  induction N with
  | zero => exact ⟨measurable_const,fun n a => integrable_const (atWord n (pack 1 0 x) a)⟩
  | succ i ih =>
    have hu : i < g.size := hi
    obtain ⟨hy,hm⟩ := ih hu.le
    exact ⟨advance_adapted hB (g.asc _ hu) hy _ _ _ _,
      advance_moments hB (g.mem hu.le).1 (g.asc _ hu) hy hm _ _ _ _⟩

theorem runs (hB : StandardDrivers P F B) (n : ℕ) (k : Fin d) (b l : ℝ) (z x : Space d)
    (g : Grid 1) :
    Increment.Runs n k b l z (Quadrature.weight (D d) n) (actual k n) g
      (run P k b l z x B g) x := by
  constructor
  · funext A
    change (∫ _ : Ω, atWord n (pack 1 0 x) A ∂P) = _
    simp
  · exact fun _ hi => (data hB k b l z x hi.le).2.linear n
  intro i hi A
  obtain ⟨hy,hm⟩ := data hB k b l z x hi.le
  exact advance_integral hB (g.mem hi.le).1 (g.asc _ hi) hy hm k b l z A

#print axioms data
#print axioms runs

end Draw
end
end Landau.Sharp
