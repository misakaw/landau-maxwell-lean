module
public import Sharp.Sill29Vertices
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Sill
variable {d : ℕ}

open LatticeFlow (Bounded Coeff Motion Expansion Regular poly)
variable {q : ℕ} {i j u : Fin q} {a b c t : ℝ}
open SingleAxis (join join_hot join_cold block block_hh block_hc block_ch block_cc)
open Recursion (Index pack)
open Flex (Mat)
variable {k : Fin (q+1)} {x : State q}

open Hinge (Coefs)
open Intrinsic (entries variation)
open Vista (hotAt coldAt)
open Landau.Velocity.Walk
variable {p : ℝ → Frame} {d : ℝ → Data} {T δ ξ r l : ℝ} {w v : Coefs}

open Vista (Strip normFactor clock)
open Dual.SplitHeat.BeamModel (beta)
open Landau.Velocity.Atom
open LatticeFlow (Law Model poly avg)
open LimitCost (amountAt meanCost covCost)
variable {m : ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {P : ι → State q} {Q : κ → State q} {W : ℝ → ι → ℝ} {V : ℝ → κ → ℝ}
  {j : Fin q}

def cost (p : ℝ → Frame) (k : Fin (q+1)) (T δ ξ a b : ℝ)
    (P : ι → State q) (W : ℝ → ι → ℝ) (Q : κ → State q) (V : ℝ → κ → ℝ) :=
  let X := restore p k (hotScale q T δ) 1
  let Y := restore p k (coldScale q T δ) 1
  (((q:ℝ)+1)-(q:ℝ)*δ)*avg P W 1 (fun x => meanCost k T δ a b ξ (X x)) +
  ((q:ℝ)*δ)*avg Q V 1 (fun x => meanCost k T δ a b ξ (Y x)) +
  avg P W 1 (fun x => covCost k T δ a b ξ (X x))

theorem Prepared.cost_eq [NeZero q] (h : Prepared q d p (δ/scale T) ξ)
    (hu : Strip (q+1) T δ m) (hξ : ξ ∈ Ioc 0 (scale T))
    (lh : Law (poly view 4) (system q 1 d) (start 0) P W)
    (lc : Law (poly view 4) (system q 0 d) (start (fun i => diag i j)) Q V)
    (k : Fin (q+1)) (a b : ℝ) :
    amountAt k (k.succAbove j) T δ ξ a b = cost p k T δ ξ a b P W Q V := by
  have h₁ := hξ.2.trans hu.short
  have h₂ : ξ ∈ Ioo (0:ℝ) 1 := ⟨hξ.1,by linarith only [h₁]⟩
  obtain ⟨hh,hc⟩ := h.vertices hu h₂ k j
  obtain ⟨he,hf⟩ :=
    hh.prices lh hu.dim hu.time (Ioc_subset_Icc_self hu.range) h₂ h₁ a b
  have hg := (hc.prices lc hu.dim hu.time (Ioc_subset_Icc_self hu.range) h₂ h₁ a b).1
  rw [amountAt,he,hg,hf]
  simp [cost,order,restore]

#print axioms Prepared.cost_eq

end Sill
end
end Landau.Sharp
