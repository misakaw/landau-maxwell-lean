module
public import Sharp.Recursion29Matching
public import Sharp.Hinge29Jet
public import Sharp.Hinge29Signal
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
variable {P Q R S : Batch d ι} {p q : Limit d ι}
    {g₁ : ℕ → ℕ → Mat d} {ξ δ : ℝ} {a : ℕ → ℝ}
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open Hinge (Coefs atStep stepSlope gain relative_mem)
open Intrinsic (entries variation initial)
variable {v : ℝ} {z : Space d} {θ : ℝ}
abbrev Data (d : ℕ) := ℝ × Coefs × Coefs × Space d
abbrev MeshData (d : ℕ) := ℕ → ℕ → Data d
abbrev EdgeData (d : ℕ) := ℝ → Mat d → Data d

def Tends (k : Fin d) (G : ℕ → Grid T) (C : ∀ n, Word (G n).size (Pair d))
    (D : MeshData d) (L : EdgeData d) : Prop :=
  ∀ ⦃φ : ℕ → ℕ⦄, Tendsto φ atTop atTop → ∀ ⦃j : ℕ → ℕ⦄,
    (∀ m, j m < (G (φ m)).size) →
    ∀ ⦃r⦄, r ∈ Icc (0:ℝ) 1 → ∀ ⦃O⦄, Fixed k O →
    Tendsto (fun m => node d (G (φ m)) (j m)) atTop (𝓝 r) →
    Tendsto (fun m => axes k G C (φ m) (j m)) atTop (𝓝 O) →
    Tendsto (fun m => D (φ m) (j m)) atTop (𝓝 (L r O))

theorem Tends.near {D : MeshData d} {L : EdgeData d}
    (hD : Tends k G C D L) {F : Data d → Field d ι}
    (hf : Continuous (fun z : Data d × Space d => F z.1 z.2)) :
    Near k G C (fun n i => F (D n i)) (fun r O => F (L r O)) := by
  intro φ hφ j hj r hr O ho ht hv z x hz
  exact (hf.tendsto _).comp ((hD hφ hj hr ho ht hv).prodMk_nhds hz)

theorem root_limit (hd : 4 ≤ d) (hT : 0 < T) (hg : March.Fine G)
    (hφ : Tendsto φ atTop atTop) (hj : ∀ m, i₀ m < (G (φ m)).size) :
    Tendsto (fun m => root d (G (φ m)) (i₀ m)) atTop (𝓝 0) :=
  Loom.root_tendsto (Intrinsic.fine hd hT hg) hφ hj

def positive (d : ℕ) (G : ℕ → Grid T) (δ : ℝ) (a : ℕ → ℝ) (n i : ℕ) : Data d :=
  (root d (G n) i,atStep d (G n) δ (a n) i,stepSlope d (G n) δ (a n) i,0)

def positiveAt (d : ℕ) (T δ ξ r : ℝ) : Data d :=
  (0,entries d (δ/scale T) ξ r 0,variation d (δ/scale T) ξ r 0,0)

theorem positive_tends (hd : 4 ≤ d) (hT : 0 < T)
    (hδ : δ ∈ Icc (0:ℝ) (scale T)) (hg : March.Fine G)
    (hξ : ξ ∈ Ioo (0:ℝ) 1) (ha : Tendsto a atTop (𝓝 ξ)) (k : Fin d)
    (C : ∀ n, Word (G n).size (Pair d)) :
    Tends k G C (positive d G δ a) (fun r _ => positiveAt d T δ ξ r) := by
  intro φ hφ i hi r hr O _ ht _
  have hu := root_limit hd hT hg hφ hi
  have hl := relative_mem hT hδ
  have he := Intrinsic.entries_limit hd hl ⟨hξ.1.le,hξ.2⟩ hr (ha.comp hφ) ht hu
  have hv := Intrinsic.variation_limit hd hl hξ hr (ha.comp hφ) ht hu
  exact hu.prodMk_nhds (he.prodMk_nhds (hv.prodMk_nhds tendsto_const_nhds))

#print axioms Tends.near
#print axioms positive_tends

end Recursion
end
end Landau.Sharp
