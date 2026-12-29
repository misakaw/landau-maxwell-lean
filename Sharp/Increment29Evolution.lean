module
public import Sharp.Increment29Table
public import Sharp.Loom29Average
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Increment
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open Flex (Mat)
open BeamModel (beta)
open Loom (Row Table Slots atWord applyTo)
open Recursion (Linear basis)
open scoped Matrix BigOperators
variable {k i j : Fin d} {n m : ℕ} {r l b h θ : ℝ}
    {x u z : Space d} {Ω Λ : Type} [Fintype Ω] [Fintype Λ]
variable {w : Ω → ℝ} {G : Ω → Noise d}
    {w' : Λ → ℝ} {G' : Λ → Noise d}
    {g : Grid (1:ℝ)} {H : ℕ → Grid 1}

abbrev Output (d n : ℕ) := Row (Slots (Slot d) n)
abbrev Functional (d : ℕ) := (State d → ℝ) → ℝ

def project (n : ℕ) (Z : ℕ → Functional d) (i : ℕ) : Output d n :=
  fun a => Z i (fun X => atWord n X a)

structure Runs (n : ℕ) (k : Fin d) (b l : ℝ) (z : Space d)
    (w : Ω → ℝ) (G : Ω → Noise d) (g : Grid 1) (Z : ℕ → Functional d) (x : Space d) : Prop where
  start : project n Z 0 = atWord n (pack 1 0 x)
  respects : ∀ i < g.size, Loom.Respects n (Z i)
  step : ∀ i < g.size, ∀ a : Slots (Slot d) n,
    project n Z (i+1) a = Z i (fun X => ∑ u, w u *
      atWord n (update k b l z (g.time i) (Real.sqrt (g.dt i)) (G u) X) a)

variable {Z : ℕ → Functional d}

theorem Runs.propagate (hw : Balanced k w G) (h : Runs n k b l z w G g Z x) :
    Loom.Propagates n g w (tensors k b l z G g) 0 (project n Z) := by
  refine Loom.propagate (Z:=Z) h.respects (fun _ _ => hw.aligned b l z _) ?_
  intro i hi a
  simp only [tensors,Pi.zero_apply,step_eq]
  exact h.step i hi a

variable {Y₁ Y₂ : ℕ → ℕ → Functional d}

theorem exchange (hw : Balanced k w G) (hv : Balanced k w' G')
    (hg : March.Fine H)
    (he : ∀ m, Runs n k b l z w G (H m) (Y₁ m) x)
    (hf : ∀ m, Runs n k b l z w' G' (H m) (Y₂ m) x) :
    Tendsto (fun m => project n (Y₁ m) (H m).size-project n (Y₂ m) (H m).size)
      atTop (𝓝 0) :=
  (hw.matching hv b l z H).moments (X:=fun m => project n (Y₁ m))
    (Y:=fun m => project n (Y₂ m)) hg
    (Eventually.of_forall fun m => (he m).propagate hw)
    (Eventually.of_forall fun m => (hf m).propagate hv)
    (Eventually.of_forall fun m => ⟨(he m).start,(hf m).start⟩)

theorem bounded (hw : Balanced k w G) (hg : March.Fine H)
    (he : ∀ m, Runs n k b l z w G (H m) (Y₁ m) x) :
    ∃ C : ℝ, ∀ᶠ m in atTop, ∀ i, i ≤ (H m).size →
      ‖project n (Y₁ m) i‖ ≤ C := by
  obtain ⟨c,hc,hb⟩ := ((hw.matching hw b l z H).paired hg n).capped
  refine ⟨Real.exp (c*1)*‖atWord n (pack 1 0 x)‖,?_⟩
  filter_upwards [hb] with m hm
  exact fun i hi => ((he m).propagate hw).evolves.uniform hm hc
    (le_of_eq (congrArg norm (he m).start)) hi

#print axioms exchange
#print axioms bounded

end Increment
end
end Landau.Sharp
