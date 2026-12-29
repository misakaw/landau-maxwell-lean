module
public import Sharp.Recursion29Word
public import Sharp.Recursion29Symmetry
public import Sharp.Loom29Matching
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
    {F G : Space d → ℝ}
variable {p q : Space d → Table ι}
def sample (k : Fin d) (O : Mat d) (p : Space d → Table ι) (σ : Sign d) :=
  p (pull k O σ)

def First (p : Space d → Table ι) : Prop :=
  ∀ a b, Linear (fun u => p u a b)

def Second (k : Fin d) (q : Space d → Table ι) : Prop :=
  ∀ a b, Stable k (fun u => q u a b)

theorem sample_one (k : Fin d) (p : Space d → Table ι) :
    sample k 1 p = fun σ => p (Roll.unit k σ) := by
  funext σ
  simp only [sample,pull,Matrix.transpose_one,Matrix.one_mulVec]

theorem First.aligned (hp : First p) (k : Fin d) (O : Mat d) :
    Loom.aligned (uniform (Sign d)) (sample k O p) := by
  refine ⟨uniform_mass _,fun i j => ?_⟩
  rw [uniform_formula]
  exact (hp i j).centered _ _

theorem First.square (hp : First p) (hd : 2 ≤ d) (ho : Fixed k O) :
    Loom.squareField (uniform (Sign d)) (sample k O p) =
      Loom.squareField (uniform (Sign d)) (sample k 1 p) := by
  funext a b c e
  rw [sample_one]
  simp only [Loom.squareField,mul_assoc (uniform _ _),uniform_formula]
  exact (Linear.pair hd (hp a b) (hp c e) k) ho

theorem Second.drift (hq : Second k q) (ho : Fixed k O) :
    Loom.meanDrift (uniform (Sign d)) (sample k O q) =
      Loom.meanDrift (uniform (Sign d)) (sample k 1 q) := by
  funext a b
  rw [sample_one,Loom.meanDrift,Loom.meanDrift,uniform_formula,uniform_formula]
  exact hq a b ho

theorem sample_tendsto {p : ℕ → Space d → Table ι} {P : Space d → Table ι}
    {v : ℕ → Mat d} (k : Fin d)
    (hp : ∀ z : ℕ → Space d, ∀ x, Tendsto z atTop (𝓝 x) →
      Tendsto (fun n => p n (z n)) atTop (𝓝 (P x)))
    (hv : Tendsto v atTop (𝓝 O)) :
    Tendsto (fun n => sample k (v n) (p n)) atTop (𝓝 (sample k O P)) := by
  apply tendsto_pi_nhds.mpr
  intro σ
  have hc : Continuous (fun A : Mat d => pull k A σ) := by unfold pull;fun_prop
  exact hp (fun n => pull k (v n) σ) (pull k O σ) ((hc.tendsto O).comp hv)

#print axioms First.aligned
#print axioms First.square
#print axioms Second.drift

end Recursion
end
end Landau.Sharp
