module
public import Sharp.Reference29Shadow
public import Sharp.Recursion29Agree
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Reference
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open Roll (Sign Pair)
open Branch (Word)
open March (Grid)
open Vista (hotAt coldAt)
open Flex (Mat)
open Hinge (node root course)
open Intrinsic (initial)
open Recursion (Index State mean cov pack shadow model tilt)
open Matrix (vecMulVec)
open BeamModel (beta)
open scoped BigOperators Matrix
variable {T δ l b r θ : ℝ} {k i j : Fin d} {x u z : Space d}
    {g : Grid T} {σ : Word g.size (Sign d)} {n : ℕ} {w : ℕ → Space d}
open Recursion (leading trailing fixed front back sample Paths pathStep beginAt
  uniform moments euler Data MeshData)
open Loom (Slots atWord)
variable {φ I : ℕ → ℕ} {G : ℕ → Grid T} {W : ℕ → ℕ → Space d}

def input (l r : ℝ) (z : Space d) : Data d := (0,initial d l r,0,z)

def dataAt (G : ℕ → Grid T) (δ : ℝ) (W : ℕ → ℕ → Space d) (m i : ℕ) :=
  input (δ/scale T) (node d (G m) i) (W m i)

def Approaches (G : ℕ → Grid T) (W : ℕ → ℕ → Space d) (z : Space d) : Prop :=
  ∀ ⦃φ : ℕ → ℕ⦄, Tendsto φ atTop atTop → ∀ ⦃I : ℕ → ℕ⦄,
    (∀ m, I m < (G (φ m)).size) →
    ∀ ⦃r⦄, r ∈ Icc (0:ℝ) 1 →
    Tendsto (fun m => node d (G (φ m)) (I m)) atTop (𝓝 r) →
    Tendsto (fun m => W (φ m) (I m)) atTop (𝓝 z)

theorem Approaches.steady (G : ℕ → Grid T) (z : Space d) :
    Approaches G (fun _ _ => z) z :=
  by intro φ _ I _ r _ _;exact tendsto_const_nhds

theorem input_cont (d : ℕ) (l : ℝ) :
    Continuous (fun p : ℝ × Space d => input l p.1 p.2) := by
  have hc : Continuous (fun r => initial d l r) := by
    apply continuous_pi
    intro i
    cases i <;> simp only [initial] <;> fun_prop
  exact continuous_const.prodMk ((hc.comp continuous_fst).prodMk
    (continuous_const.prodMk continuous_snd))

theorem shadow_step (hd : 4 ≤ d) (hT : 0 < T) (k : Fin d)
    (G : ℕ → Grid T) (δ b : ℝ) (W : ℕ → ℕ → Space d) (m i : ℕ)
    (s : Sign d) (X : State d) :
    pathStep (Intrinsic.grid hd hT (G m))
      (fixed k (front k b (dataAt G δ W)) m)
      (fixed k (back k b (dataAt G δ W)) m) i s X =
      euler k (G m) b (δ/scale T) (W m) i s X := by
  rw [pathStep,fixed,fixed,Recursion.sample_one,Recursion.sample_one,front,back,
    Recursion.scaled_step]
  simp only [dataAt,input,Recursion.initial_second k (δ/scale T) (node d (G m) i)
    b (root d (G m) i)]
  rfl

theorem shadow_paths (hd : 4 ≤ d) (hT : 0 < T) (k : Fin d)
    (G : ℕ → Grid T) (x : Space d) (δ : ℝ) (W : ℕ → ℕ → Space d) (m : ℕ) :
    Paths (Intrinsic.grid hd hT (G m))
      (fixed k (front k (hotAt δ T k x) (dataAt G δ W)) m)
      (fixed k (back k (hotAt δ T k x) (dataAt G δ W)) m)
      (shadow k (G m) x δ (W m)) (beginAt (coldAt δ T k x)) := by
  refine ⟨fun _ => rfl,?_⟩
  intro i hi σ
  have hi' : i < (G m).size := hi
  exact (Branch.succ (beginAt (coldAt δ T k x))
    (euler k (G m) (hotAt δ T k x) (δ/scale T) (W m)) σ hi').trans
    (shadow_step hd hT k G δ _ W m i _ _).symm

#print axioms shadow_paths

end Reference
end
end Landau.Sharp
