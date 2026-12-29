module
public import Sharp.Sill29Recovery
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

def hotScale (q : ℕ) (T δ : ℝ) := 1/normFactor (q+1) δ T
def coldScale (q : ℕ) (T δ : ℝ) :=
  1/(normFactor (q+1) δ T*Real.sqrt (clock (beta (q+1)) T))

theorem head (k : Fin (q+1)) (T δ : ℝ) :
    hotAt δ T k (Keel.unit k) = hotScale q T δ*1 ∧
    coldAt δ T k (Keel.unit k) = join k 0 (fun _ => hotScale q T δ*0) := by
  constructor
  · simp [hotAt,Keel.unit,hotScale]
  funext i
  rcases Fin.eq_self_or_eq_succAbove k i with hi|⟨j,hi⟩ <;> subst i
  · simp [coldAt,Shift.off,join_hot,e]
  · simp [coldAt,Shift.off,join_cold,e,Keel.unit,Fin.succAbove_ne]

theorem tail (k : Fin (q+1)) (j : Fin q) (T δ : ℝ) :
    hotAt δ T k (Keel.unit (k.succAbove j)) = coldScale q T δ*0 ∧
    coldAt δ T k (Keel.unit (k.succAbove j)) =
      join k 0 (fun i => coldScale q T δ*diag i j) := by
  have h : k ≠ k.succAbove j := Ne.symm (Fin.succAbove_ne _ _)
  constructor
  · simp [hotAt,Keel.unit,h]
  funext i
  rcases Fin.eq_self_or_eq_succAbove k i with hi|⟨l,hi⟩ <;> subst i
  · simp [coldAt,Shift.off,join_hot,e]
  · simp [coldAt,Shift.off,join_cold,Keel.unit,Pi.single_apply,h,coldScale,
      (Fin.succAbove_right_injective (p:=k)).eq_iff,diag]

theorem strip_range (hu : Strip (q+1) T δ m) :
    δ/scale T ∈ Icc (0:ℝ) 1 := by
  have ht := Dual.SplitHeat.Rectangle.positive hu.time
  exact ⟨(div_pos hu.range.1 ht).le,(div_le_one ht).mpr hu.range.2⟩

theorem Prepared.vertices [NeZero q] (h : Prepared q d p (δ/scale T) ξ)
    (hu : Strip (q+1) T δ m) (hξ : ξ ∈ Ioo (0:ℝ) 1)
    (k : Fin (q+1)) (j : Fin q) :
    Model k (Keel.unit k) T δ ξ view (system q 1 d) (start 0)
      (restore p k (hotScale q T δ)) ∧
    Model k (Keel.unit (k.succAbove j)) T δ ξ view (system q 0 d)
      (start (fun i => diag i j)) (restore p k (coldScale q T δ)) := by
  obtain ⟨ha,hb⟩ := head k T δ
  obtain ⟨hc,he⟩ := tail k j T δ
  exact ⟨h.model hu.dim (strip_range hu) hξ ha hb,h.model hu.dim (strip_range hu) hξ hc he⟩

#print axioms Prepared.vertices

end Sill
end
end Landau.Sharp
