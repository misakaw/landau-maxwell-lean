module
public import Sharp.Recursion29Signs
public import Sharp.Hinge29Compact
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
abbrev Field (d : ℕ) (ι : Type*) := Space d → Table ι
abbrev Batch (d : ℕ) (ι : Type*) := ℕ → ℕ → Field d ι
abbrev Limit (d : ℕ) (ι : Type*) := ℝ → Mat d → Field d ι

def axes (k : Fin d) (G : ℕ → Grid T) (C : ∀ n, Word (G n).size (Pair d))
    (n i : ℕ) := course k (G n) (C n) (i+1)

def moving (k : Fin d) (G : ℕ → Grid T) (C : ∀ n, Word (G n).size (Pair d))
    (P : Batch d ι) (n i : ℕ) := sample k (axes k G C n i) (P n i)

def fixed (k : Fin d) (P : Batch d ι) (n i : ℕ) := sample k 1 (P n i)

/-- Convergence along selected steps with a limiting time and orientation. -/
def Near (k : Fin d) (G : ℕ → Grid T) (C : ∀ n, Word (G n).size (Pair d))
    (P : Batch d ι) (p : Limit d ι) : Prop :=
  ∀ ⦃φ : ℕ → ℕ⦄, Tendsto φ atTop atTop → ∀ ⦃j : ℕ → ℕ⦄,
    (∀ m, j m < (G (φ m)).size) →
    ∀ ⦃r⦄, r ∈ Icc (0:ℝ) 1 → ∀ ⦃O⦄, Fixed k O →
    Tendsto (fun m => node d (G (φ m)) (j m)) atTop (𝓝 r) →
    Tendsto (fun m => axes k G C (φ m) (j m)) atTop (𝓝 O) →
    ∀ (z : ℕ → Space d) (x : Space d), Tendsto z atTop (𝓝 x) →
    Tendsto (fun m => P (φ m) (j m) (z m)) atTop (𝓝 (p r O x))

variable {P Q R S : Batch d ι} {p q : Limit d ι}

theorem matching [DecidableEq ι] (hd : 4 ≤ d) (hT : 0 < T)
    (hP : Near k G C P p) (hQ : Near k G C Q q)
    (hR : Near k G C R p) (hS : Near k G C S q)
    (hp : ∀ r ∈ Icc (0:ℝ) 1, ∀ O, Fixed k O → First (p r O))
    (hq : ∀ r ∈ Icc (0:ℝ) 1, ∀ O, Fixed k O → Second k (q r O)) :
    Loom.Matching (fun n => Intrinsic.grid hd hT (G n))
      (uniform (Sign d)) (moving k G C P) (moving k G C Q)
      (uniform (Sign d)) (fixed k R) (fixed k S) := by
  intro φ hφ j hj
  let v (m : ℕ) := axes k G C (φ m) (j m)
  obtain ⟨ψ,hψ,r,hr,O,ho,ht,hv⟩ := Hinge.frames_subseq (G:=G) (φ:=φ) (i₀:=j)
    (v:=v) hd hT k hj (fun _ => course_fixed _ _ _ _)
  have hj' (m : ℕ) : (j ∘ ψ) m < (G ((φ ∘ ψ) m)).size := hj _
  have hn {A : Batch d ι} {a : Limit d ι} (ha : Near k G C A a) :=
    ha (hφ.comp hψ) hj' hr ho ht hv
  exact ⟨ψ,hψ,sample k O (p r O),sample k O (q r O),sample k 1 (p r O),
    sample k 1 (q r O),sample_tendsto k (hn hP) hv,sample_tendsto k (hn hQ) hv,
    sample_tendsto k (hn hR) tendsto_const_nhds,sample_tendsto k (hn hS) tendsto_const_nhds,
    (hq r hr O ho).drift ho,(hp r hr O ho).square (by omega) ho⟩

#print axioms matching

end Recursion
end
end Landau.Sharp
