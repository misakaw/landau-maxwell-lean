module
public import Sharp.Draw29Converge
public import Sharp.SignKernel29Step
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
open Moment (monomial monomial_append)
open Increment (project)
variable {H : ℕ → Grid 1} {X : ℕ → Ω → State d} {p q : State d → ℝ}

theorem signs_plus (hp : Test p) (hq : Test q)
    (k : Fin d) (b l : ℝ) (z x : Space d) (g : Grid 1) (i : ℕ) :
    SignKernel.run k b l z x g i (fun X => p X+q X) =
      SignKernel.run k b l z x g i p + SignKernel.run k b l z x g i q := by
  obtain ⟨n,hn⟩ := hp.poly
  obtain ⟨m,hm⟩ := hq.poly
  unfold SignKernel.run
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun _ _ => ?_
  exact Seed.lin_add _ (hn _) (hm _)

theorem signs_left (hp : Test p) (c : ℝ)
    (k : Fin d) (b l : ℝ) (z x : Space d) (g : Grid 1) (i : ℕ) :
    SignKernel.run k b l z x g i (fun X => c*p X) =
      c*SignKernel.run k b l z x g i p := by
  obtain ⟨n,hn⟩ := hp.poly
  unfold SignKernel.run
  rw [Finset.mul_expect]
  exact Finset.expect_congr rfl fun _ _ => March.Readout.mul _ (hn _) c

variable [IsProbabilityMeasure P]

theorem match_word (hd : 2 ≤ d) (hB : StandardDrivers P F B)
    (hg : March.Fine H) (hl : 0 ≤ l) (k : Fin d) (b : ℝ) (z x : Space d)
    (A : Slots (Slot d) n) :
    Tendsto (fun j => SignKernel.run k b l z x (H j) (H j).size (monomial A) -
      run P k b l z x B (H j) (H j).size (monomial A)) atTop (𝓝 0) := by
  have ht := Increment.exchange (Increment.balanced_signs hd k n)
    (Increment.balanced_actual hd k n) hg (Y₁:=fun j => SignKernel.run k b l z x (H j))
    (Y₂:=fun j => run P k b l z x B (H j))
    (fun j => SignKernel.runs hd hl k n b z x (H j)) (fun j => runs hB n k b l z x (H j))
  exact tendsto_pi_nhds.mp ht A

theorem transfer (hd : 2 ≤ d) (hB : StandardDrivers P F B)
    (hg : March.Fine H) (hl : 0 ≤ l) (ht : Approaches P (terminal k b l z x B H) Y)
    (hp : Test p) :
    Tendsto (fun j => SignKernel.run k b l z x (H j) (H j).size p) atTop
      (𝓝 (∫ w, p (Y w) ∂P)) := by
  induction hp with
  | word a =>
    have hu := read_word hd hB hg ht a
    have hv := (match_word hd hB hg hl k b z x a).add hu.2
    simp only [run,terminal,sub_add_cancel,zero_add] at hv
    exact hv
  | plus hp hq hi hj =>
    rw [integral_add (read_test hd hB hg ht hp).1 (read_test hd hB hg ht hq).1]
    simp only [signs_plus hp hq]
    exact hi.add hj
  | left c hp hi =>
    simp only [signs_left hp,integral_const_mul]
    exact hi.const_mul c

#print axioms match_word
#print axioms transfer

end Draw
end
end Landau.Sharp
