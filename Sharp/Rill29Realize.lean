module
public import Sharp.Rill29Prepared
public import Sharp.Sill29Cost
public import Sharp.Splice29System
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Rill
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open BeamModel (beta)
open Vista (clock damp cap)
open Arch (rewind cutoff time)
open Intrinsic (width instant speed distance baseVar entries variation)
variable {ξ r S l : ℝ}

open Sill (State cost)
open Vista (Strip)
open LimitCost (amountAt)
open Splice (Path hotSeed coldSeed moments book)

/-- Recover the exact fourth-moment cost on the original time strip.
The point sets include both hot and cold data and the same two signed
laws work for every choice of the correction parameters. -/
theorem realize {q : ℕ} {T δ v : ℝ} (hu : Strip (q+1) T δ v)
    (hξ : ξ ∈ Ioc 0 (scale T)) (k : Fin (q+1)) (j : Fin q) :
    let c := profile (q+1) (Intrinsic.width (q+1) ξ)
    let p := frame (q+1) (δ/scale T) ξ
    ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ)
      (P : ι → State q) (W : ℝ → ι → ℝ) (Q : κ → State q) (V : ℝ → κ → ℝ),
      Path q c hotSeed (moments P W 1 book) ∧
      Path q c coldSeed (moments Q V 0 book) ∧
      ∀ a b, amountAt k (k.succAbove j) T δ ξ a b = cost p k T δ ξ a b P W Q V := by
  have hd := hu.dim
  have : NeZero q := ⟨by omega⟩
  have hi : ξ ∈ Ioo (0:ℝ) 1 := ⟨hξ.1,hξ.2.trans_lt (Hinge.scale_valid hu.time).2⟩
  have h := ready hu.dim (Sill.strip_range hu) hi
  obtain ⟨ι,hι,P,W,hP⟩ := h.smooth.law 1 (Sill.start (0 : Fin q → ℝ))
  obtain ⟨κ,hκ,Q,V,hQ⟩ := h.smooth.law 0 (Sill.start (fun i => Sill.diag i j))
  exact ⟨ι,κ,hι,hκ,P,W,Q,V,Splice.hot_path hP,Splice.cold_path hQ,h.cost_eq hu hξ hP hQ k⟩

#print axioms realize

end Rill
end
end Landau.Sharp
