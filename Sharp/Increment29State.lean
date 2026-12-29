module
public import Sharp.Increment29Channels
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

/-- One constant component, a cumulative scalar motion, and an
unrotated observation. -/
abbrev Slot (d : ℕ) := Option (Option (Fin d))
abbrev State (d : ℕ) := Row (Slot d)

def pack (a s : ℝ) (x : Space d) : State d
  | none => a
  | some none => s
  | some (some i) => x i

def view (X : State d) : Space d := fun i => X (some (some i))

def temperature (k : Fin d) (l r : ℝ) (i : Fin d) : ℝ :=
  Hinge.split k (Real.sqrt (2*r+l/(1+beta d))) 1 i

def diffusion (k : Fin d) (l r : ℝ) (v : Space d) : Space d :=
  fun i => temperature k l r i * v i

def field (k : Fin d) (b l : ℝ) (z : Space d) (r : ℝ) (g : Noise d) (X : State d) :
    State d :=
  pack 0 ((turn g ⬝ᵥ z)*X none)
    (fun i => e k i*(turn g ⬝ᵥ view X) + (temperature k l r i*heat g i-b*turn g i)*X none)

def update (k : Fin d) (b l : ℝ) (z : Space d) (r θ : ℝ) (g : Noise d) (X : State d) :=
  X + θ • field k b l z r g X

def drift (k : Fin d) (b : ℝ) (u y : Space d) : Space d :=
  fun i => e k i*(u ⬝ᵥ y) - b*u i

def addHeat (k : Fin d) (b l r θ : ℝ) (u v y : Space d) : Space d :=
  y + θ • (drift k b u y + diffusion k l r v)

theorem pack_step (k : Fin d) (b l : ℝ) (z : Space d) (r θ s : ℝ) (u v x : Space d) :
    update k b l z r θ (pair u v) (pack 1 s x) =
      pack 1 (s+θ*(u ⬝ᵥ z)) (addHeat k b l r θ u v x) := by
  have hv : view (pack 1 s x) = x := rfl
  have hu : turn (pair u v) = u := rfl
  have hh : heat (pair u v) = v := rfl
  funext a
  cases a with
  | none => simp [update,field,pack]
  | some a =>
    cases a with
    | none => simp [update,field,pack,hu]
    | some i =>
      simp only [update,field,pack,hv,hu,hh,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        addHeat,drift,diffusion]
      ring

theorem linear_state (k : Fin d) (b l : ℝ) (z : Space d) (r : ℝ)
    (g : Noise d) (a : Slot d) : Linear (fun X => field k b l z r g X a) := by
  cases a with
  | none => exact Linear.zero
  | some a =>
    cases a with
    | none => exact (Linear.coord none).left _
    | some i =>
      have he : Linear (fun X : State d => turn g ⬝ᵥ view X) :=
        Linear.sum (h:=fun X j => turn g j*X (some (some j))) fun _ => (Linear.coord _).left _
      exact (he.left _).plus ((Linear.coord none).left _)

theorem linear_noise (k : Fin d) (b l : ℝ) (z : Space d) (r : ℝ)
    (X : State d) (a : Slot d) : Linear (fun g => field k b l z r g X a) := by
  have he (y : Space d) : Linear (fun g : Noise d => turn g ⬝ᵥ y) :=
    Linear.sum (h:=fun (g : Noise d) j => g (.inl j)*y j) fun _ => (Linear.coord _).right _
  cases a with
  | none => exact Linear.zero
  | some a =>
    cases a with
    | none => exact (he z).right _
    | some i =>
      have hh : Linear (fun g : Noise d => heat g i) := Linear.coord (ι:=Channel d) (Sum.inr i)
      have hu : Linear (fun g : Noise d => turn g i) := Linear.coord (ι:=Channel d) (Sum.inl i)
      exact ((he (view X)).left (e k i)).plus
        (((hh.left (temperature k l r i)).minus (hu.left b)).right (X none))

#print axioms pack_step
#print axioms linear_state
#print axioms linear_noise

end Increment
end
end Landau.Sharp
