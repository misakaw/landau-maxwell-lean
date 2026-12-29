module
public import Sharp.Recursion29Stage
public import Sharp.Recursion29Zero
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Recursion
variable {d : ℕ}

open Loom (Row Table Slots atWord applyTo)
open scoped BigOperators
variable {ι α β : Type*} {f g : Row ι → ℝ}
open Flex (Mat)
open Roll (Sign)
open Hinge (Fixed pull)
open scoped Matrix
variable {O A B : Mat d} {k i j : Fin d} {x u : Space d}
    {F : Space d → ℝ}
open March (Grid)
open Branch (Word)
open Roll (Pair)
open Hinge (course course_fixed node root)
variable {T r : ℝ} {G : ℕ → Grid T}
    {C : ∀ n, Word (G n).size (Pair d)}
    {φ i₀ : ℕ → ℕ}
variable {ξ δ : ℝ} {a : ℕ → ℝ}
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open Hinge (Coefs atStep stepSlope gain relative_mem)
open Intrinsic (entries variation initial)
variable {v : ℝ} {z : Space d} {θ : ℝ}
open Vista (hotAt coldAt)
open Hinge (direction position covariance dotPosition dotCovariance signal signalStep
    moves dotMoves shifts dotShifts heats dotHeats pushed)
variable {g : Grid T} {c : Word g.size (Pair d)} {σ : Word g.size (Sign d)}
    {D : MeshData d} {L : EdgeData d} {b : ℝ} {n i₁ : ℕ}

theorem initial_Q (k : Fin d) (l r : ℝ) (u : Space d) :
    Q k (initial d l r) u = 0 := by
  simp [Q,bend,initial,Hinge.diag_combo]

theorem initial_second (k : Fin d) (l r b θ : ℝ) (u : Space d) (X : State d) :
    second k b (initial d l r) 0 0 u X = second k b (initial d l r) 0 θ u X := by
  have hh : Qdot k (initial d l r) 0 u = 0 := by
    simp [Qdot,bend,Hinge.diag_combo]
  simp only [second,delta,deltaDot,initial_Q,hh,smul_zero]

def tilt (k : Fin d) (g : Grid T) (c : Word g.size (Pair d)) (x : Space d) (i : ℕ) :=
  gain d T (node d g i) 0 • ((course k g c (i+1))ᵀ *ᵥ x)

/-- A fixed-coordinate recursion. The orientation is retained only in
the additional scalar coordinate. The mesh step is still the true step. -/
def euler (k : Fin d) (g : Grid T) (b l : ℝ) (w : ℕ → Space d)
    (i : ℕ) (s : Sign d) :=
  update k b (initial d l (node d g i)) 0 (root d g i) (w i) (Roll.unit k s)

def shadow (k : Fin d) (g : Grid T) (x : Space d) (δ : ℝ) (w : ℕ → Space d)
    (σ : Word g.size (Sign d)) :=
  Branch.run (beginAt (coldAt δ T k x))
    (euler k g (hotAt δ T k x) (δ/scale T) w) σ

def model (k : Fin d) (g : Grid T) (c : Word g.size (Pair d))
    (x : Space d) (δ : ℝ) :=
  shadow k g x δ (tilt k g c x)

theorem fixed_step (hd : 4 ≤ d) (hT : 0 < T) (k : Fin d)
    (C : ∀ n, Word (G n).size (Pair d)) (x : Space d) (δ b : ℝ) (n i : ℕ)
    (s : Sign d) (X : State d) :
    pathStep (Intrinsic.grid hd hT (G n))
      (fixed k (front k b (reference k G C x δ)) n)
      (fixed k (back k b (reference k G C x δ)) n) i s X =
      euler k (G n) b (δ/scale T) (tilt k (G n) (C n) x) i s X := by
  rw [pathStep,fixed,fixed,sample_one,sample_one,front,back,scaled_step]
  simp only [reference,endpointAt,initial_second k (δ/scale T) (node d (G n) i)
    b (root d (G n) i)]
  rfl

theorem model_paths (hd : 4 ≤ d) (hT : 0 < T) (k : Fin d)
    (C : ∀ n, Word (G n).size (Pair d)) (x : Space d) (δ : ℝ) (n : ℕ) :
    Paths (Intrinsic.grid hd hT (G n))
      (fixed k (front k (hotAt δ T k x) (reference k G C x δ)) n)
      (fixed k (back k (hotAt δ T k x) (reference k G C x δ)) n)
      (model k (G n) (C n) x δ) (beginAt (coldAt δ T k x)) := by
  refine ⟨fun _ => rfl,?_⟩
  intro i hi σ
  have hi' : i < (G n).size := hi
  exact (Branch.succ (beginAt (coldAt δ T k x))
    (euler k (G n) (hotAt δ T k x) (δ/scale T) (tilt k (G n) (C n) x)) σ hi').trans
    (fixed_step hd hT k C x δ _ n i _ _).symm

#print axioms initial_second
#print axioms model_paths

end Recursion
end
end Landau.Sharp
