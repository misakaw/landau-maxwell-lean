module
public import Sharp.Sill29Local
public import Sharp.LatticeFlow29Price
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

structure Prepared (q : ℕ) (d : ℝ → Data) (p : ℝ → Frame) (l ξ : ℝ) : Prop where
  smooth : Smooth d
  initial : (p 0).m = 0 ∧ (p 0).h = 0 ∧ (p 0).b = 0 ∧ (p 0).l = 0
  exactData : ∀ r ∈ Icc (0:ℝ) 1, Ties (d r) (p r)
  aligned : ∀ r ∈ Icc (0:ℝ) 1,
    Aligned (entries (q+1) l ξ r 0) (variation (q+1) l ξ r 0) (p r)
  moves : ∀ r ∈ Icc (0:ℝ) 1,
    Moves p r (q:ℝ)⁻¹ (entries (q+1) l ξ r 0) (variation (q+1) l ξ r 0)

theorem Prepared.model [NeZero q] (h : Prepared q d p (δ/scale T) ξ)
    (hd : 4 ≤ q+1) (hl : δ/scale T ∈ Icc (0:ℝ) 1) (hξ : ξ ∈ Ioo (0:ℝ) 1)
    {z : Space (q+1)} {g : Fin q → ℝ}
    (ha : hotAt δ T k z = c*a) (hg : coldAt δ T k z = join k 0 (fun i => c*g i)) :
    LatticeFlow.Model k z T δ ξ view (system q a d) (start g) (restore p k c) := by
  obtain ⟨hm,hh,hb,hl₀⟩ := h.initial
  refine ⟨?_,fun _ => rfl,fun r _ i => Frame.coords (p r) k c i,?_⟩
  · rw [hg]
    exact Frame.init _ hm hh hb hl₀ _ _ _
  intro r hr
  apply SingleAxis.same (uniform _ _ _)
  rw [ha]
  exact local_fit (h.exactData r hr) (h.aligned r hr) (h.moves r hr)
    (SingleAxis.clean hd hl hξ hr) k c a

#print axioms Prepared.model

end Sill
end
end Landau.Sharp
