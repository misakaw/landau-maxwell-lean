module
public import Sharp.Reference29Input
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

theorem Approaches.data (hw : Approaches G W z) (δ : ℝ)
    (hφ : Tendsto φ atTop atTop) (hi : ∀ m, I m < (G (φ m)).size)
    (hr : r ∈ Icc (0:ℝ) 1) (ht : Tendsto (fun m => node d (G (φ m)) (I m)) atTop (𝓝 r)) :
    Tendsto (fun m => dataAt G δ W (φ m) (I m)) atTop
      (𝓝 (input (δ/scale T) r z)) :=
  ((input_cont d (δ/scale T)).tendsto (r,z)).comp (ht.prodMk_nhds (hw hφ hi hr ht))

theorem fixed_limit {D : ℕ → Data d} {A : Data d}
    (k : Fin d) {f : Data d → Recursion.Field d (Index d)}
    (hf : Continuous (fun p : Data d × Space d => f p.1 p.2))
    (hD : Tendsto D atTop (𝓝 A)) :
    Tendsto (fun m => sample k 1 (f (D m))) atTop (𝓝 (sample k 1 (f A))) :=
  Recursion.sample_tendsto k (fun _ x hx =>
    (hf.tendsto (A,x)).comp (hD.prodMk_nhds hx)) tendsto_const_nhds

theorem Approaches.matching (hw : Approaches G W z) (hd : 4 ≤ d) (hT : 0 < T)
    (k : Fin d) (b δ : ℝ) :
    Loom.Matching (fun m => Intrinsic.grid hd hT (G m))
      (uniform (Sign d)) (fixed k (front k b (dataAt G δ W)))
      (fixed k (back k b (dataAt G δ W)))
      (uniform (Sign d)) (fixed k (front k b (dataAt G δ (fun _ _ => z))))
      (fixed k (back k b (dataAt G δ (fun _ _ => z)))) := by
  intro φ hφ I hi
  have hn (m : ℕ) : node d (G (φ m)) (I m) ∈ Icc (0:ℝ) 1 :=
    (Intrinsic.grid hd hT _).mem (hi m).le
  obtain ⟨r,hr,ψ,hψ,ht⟩ := isCompact_Icc.tendsto_subseq hn
  have hi' (m : ℕ) : (I ∘ ψ) m < (G ((φ ∘ ψ) m)).size := hi _
  have hw' := hw.data δ (hφ.comp hψ.tendsto_atTop) hi' hr ht
  have hv' := (Approaches.steady G z).data δ (hφ.comp hψ.tendsto_atTop) hi' hr ht
  let A := input (δ/scale T) r z
  let P := sample k 1 (leading k b A)
  let Q := sample k 1 (trailing k b A)
  exact ⟨ψ,hψ.tendsto_atTop,P,Q,P,Q,
    fixed_limit k (f:=leading k b) (Recursion.leading_cont k b) hw',
    fixed_limit k (f:=trailing k b) (Recursion.trailing_cont k b) hw',
    fixed_limit k (f:=leading k b) (Recursion.leading_cont k b) hv',
    fixed_limit k (f:=trailing k b) (Recursion.trailing_cont k b) hv',rfl,rfl⟩

#print axioms Approaches.matching

end Reference
end
end Landau.Sharp
