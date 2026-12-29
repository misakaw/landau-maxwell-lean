module
public import Sharp.Increment29State
public import Sharp.Loom29Matching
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

def table (k : Fin d) (b l : ℝ) (z : Space d) (G : Ω → Noise d) (r : ℝ) (a : Ω) :=
  Recursion.table (field k b l z r (G a))

def tensors (k : Fin d) (b l : ℝ) (z : Space d) (G : Ω → Noise d)
    (g : Grid 1) (i : ℕ) := table k b l z G (g.time i)

omit [Fintype Ω] in
theorem step_eq (k : Fin d) (b l : ℝ) (z : Space d) (G : Ω → Noise d)
    (r θ : ℝ) (a : Ω) (X : State d) :
    applyTo (Loom.step θ (table k b l z G r a) 0) X = update k b l z r θ (G a) X := by
  have he : (0 : Table (Slot d)) = Recursion.table (fun _ => 0) := rfl
  rw [he,table,Recursion.eval_step (Q:=fun _ => 0) (linear_state k b l z r (G a)) (fun _ => Linear.zero)]
  rw [smul_zero,add_zero]
  rfl

theorem Balanced.aligned (hw : Balanced k w G) (b l : ℝ) (z : Space d) (r : ℝ) :
    Loom.aligned w (table k b l z G r) :=
  ⟨hw.mass,fun i j => hw.linear (linear_noise k b l z r (basis j) i)⟩

theorem Balanced.square (hw : Balanced k w G) (hv : Balanced k w' G')
    (b l : ℝ) (z : Space d) (r : ℝ) :
    Loom.squareField w (table k b l z G r) = Loom.squareField w' (table k b l z G' r) := by
  funext a c i j
  have h := linear_noise k b l z r (basis c) a
  have h' := linear_noise k b l z r (basis j) i
  exact (hw.quadratic h h').trans (hv.quadratic h h').symm

omit [Fintype Ω] in
theorem table_cont (k : Fin d) (b l : ℝ) (z : Space d) (G : Ω → Noise d) :
    Continuous (table k b l z G) := by
  refine continuous_pi fun a => continuous_pi fun i => continuous_pi fun j => ?_
  cases i with
  | none => exact continuous_const
  | some i =>
    cases i with
    | none => exact continuous_const
    | some i =>
      simp only [table,Recursion.table,field,pack,temperature,Hinge.split]
      split <;> fun_prop

theorem Balanced.matching (hw : Balanced k w G) (hv : Balanced k w' G')
    (b l : ℝ) (z : Space d) (H : ℕ → Grid 1) :
    Loom.Matching H w (fun m => tensors k b l z G (H m)) 0
      w' (fun m => tensors k b l z G' (H m)) 0 := by
  intro φ _ I hI
  have hn (m : ℕ) := (H (φ m)).mem (hI m).le
  obtain ⟨r,_,ψ,hψ,ht⟩ := isCompact_Icc.tendsto_subseq hn
  refine ⟨ψ,hψ.tendsto_atTop,table k b l z G r,0,table k b l z G' r,0,
    ((table_cont k b l z G).tendsto _).comp ht,tendsto_const_nhds,
    ((table_cont k b l z G').tendsto _).comp ht,tendsto_const_nhds,?_,hw.square hv b l z r⟩
  funext i j
  simp [Loom.meanDrift]

#print axioms step_eq
#print axioms Balanced.matching

end Increment
end
end Landau.Sharp
