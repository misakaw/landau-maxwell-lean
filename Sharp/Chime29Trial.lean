module
public import Sharp.Chime29Restore
public import Sharp.Sway29Approx
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Chime
variable {d : ℕ}

open Glide Sway Flex
variable {n m : ℕ} {j : Fin d} {y f : ℝ} {R : Track n d} {S : Track n d}
variable {ι : Type*} [Fintype ι] {p : ι → ℝ}
variable {B c g I J v ε : ℝ}

/-- The two finite tracks attached to a single mesh. Only the endpoints
at parameters y and 0 are required to agree up to coordinates. -/
structure Trial (ι : Type*) (d : ℕ) where
  size : ℕ
  R : ι → Track size d
  S : ι → Track size d
  M : Space d
  L : ι → ℝ
  s : ℝ

namespace Trial
variable (A : Trial ι d)

structure Controlled (p : ι → ℝ) (j : Fin d) (f y B c g I J v ε : ℝ) : Prop where
  start : A.s ∈ Icc 0 y
  frame : 0 ≤ A.M j
  nn : ∀ i, 0 ≤ A.L i
  initial : f * Sway.average p A.R j A.s ≤ B+ε
  join : ∀ i, Joined j f y (A.R i) (A.S i)
  first : ∀ x ∈ Icc A.s y, ∀ i, (A.R i).BoundedAt j A.M (c+ε) (A.L i) x
  last : ∀ x ∈ Icc 0 1, ∀ i, (A.S i).BoundedAt j 0 (g+ε) (A.L i) x
  firstRate : ∀ x ∈ Icc A.s y, ∑ i, p i * (A.R i).rate x ≤ I+ε
  lastRate : ∀ x ∈ Icc 0 1, ∑ i, p i * (A.S i).rate x ≤ J+ε
  second : ∑ i, p i * A.L i ≤ v+ε

def packet (y : ℝ) (i : ι) := restore y (A.S i)

variable {A}

theorem Controlled.approx {P : ℝ} (h : A.Controlled p j f y B c g I J v ε)
    (hy : 0 < y) (hl : P-ε ≤ ∑ i, p i*(A.packet y i).cost j) :
    Approx p j f y P B c g I J v ε := by
  refine ⟨_,_,A.R,A.S,A.M,A.L,A.s,h.start,h.frame,h.nn,h.initial,
    joined p h.join (fun i => (h.last 0 (left_mem_Icc.mpr zero_le_one) i).smooth.self_of_nhds.proper),
    hl.trans_eq ?_,h.first,h.last,h.firstRate,h.lastRate,h.second⟩
  exact Finset.sum_congr rfl fun i _ => congrArg (p i * ·)
    (restore_cost hy (h.last 1 (right_mem_Icc.mpr zero_le_one) i).smooth.self_of_nhds.proper j)

end Trial

#print axioms Trial.Controlled.approx

end Chime
end
end Landau.Sharp
