module
public import Sharp.Arc28Family
public import Sharp.TiltMixed28Limit
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open AngleMix TiltMixed

def work (N : ℕ) (y a l u r : ℝ) :=
  scoreRepresentation volume (weight N) (pathDensity N y a l u)
    (cross N a) (pathScore N y a l u) r

def response (N : ℕ) (y x l u : ℝ) :=
  mixedScoreValue volume (weight N) (pathDensity N y x l u) (cross N x) (crossDot N x)
    (pathScore N y x l u) (pathTime N y x l u) x

def rawValue (N : ℕ) (y x l u : ℝ) := physicalEntropy N y x ![l,u*Real.sqrt x]

/-- The two derivative identities on a finite tree. The parameter a denotes
a fixed diagonal change of coordinates, held fixed when differentiating. -/
structure Differentiates (N : ℕ) (y : ℝ) : Prop where
  first : ∀ x ∈ Ioo (0:ℝ) (3/25), ∀ a ∈ Ioo (0:ℝ) (3/25), ∀ l u : ℝ,
    HasDerivAt (warpedEntropy N y a x l) (work N y a l u x) u
  mixed : ∀ x ∈ Ioo (0:ℝ) (3/25), ∀ l u : ℝ,
    HasDerivAt (work N y x l u) (response N y x l u) x

variable {N : ℕ}

theorem Differentiates.physical (h : Differentiates N y) (hy : y ∈ Icc (0:ℝ) (3/5))
    (hn : 0 < N) (hx : x ∈ Ioo (0:ℝ) (3/25)) (ha : a ∈ Ioo (0:ℝ) (3/25)) (l u : ℝ) :
    HasDerivAt (rawValue N y x l) (work N y a l u x) u := by
  apply ((h.first x hx a ha l u).add_const (Real.log (axialFactor a x*sideFactor a x))).congr_of_eventuallyEq
  filter_upwards [] with v
  rw [physical_relation (Ioo_subset_Ioc_self ha) (Ioo_subset_Ioc_self hx) hy hn,sub_add_cancel]
  rfl

theorem Differentiates.invariant (h : Differentiates N y) (hy : y ∈ Icc (0:ℝ) (3/5))
    (hn : 0 < N) (hx : x ∈ Ioo (0:ℝ) (3/25)) (ha : a ∈ Ioo (0:ℝ) (3/25)) (l u : ℝ) :
    work N y x l u x = work N y a l u x :=
  (h.physical hy hn hx hx l u).unique (h.physical hy hn hx ha l u)

theorem Differentiates.diagonal (h : Differentiates N y) (hy : y ∈ Icc (0:ℝ) (3/5))
    (hn : 0 < N) (hx : x ∈ Ioo (0:ℝ) (3/25)) (l u : ℝ) :
    HasDerivAt (fun r => work N y r l u r) (response N y x l u) x := by
  apply (h.mixed x hx l u).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with r hr
  exact h.invariant hy hn hr hx l u

variable {m : ℕ}

def total (w A Z : Fin m → ℝ) (N : ℕ) (y x b : ℝ) :=
  ∑ k, w k*rawValue N y x (A k) (b*Z k)

def slopeB (w A Z : Fin m → ℝ) (N : ℕ) (y x b : ℝ) :=
  ∑ k, w k*(Z k*work N y x (A k) (b*Z k) x)

def slopeX (w A Z : Fin m → ℝ) (N : ℕ) (y x b : ℝ) :=
  ∑ k, w k*(Z k*response N y x (A k) (b*Z k))

theorem Differentiates.rectangle (h : Differentiates N y) (hy : y ∈ Icc (0:ℝ) (3/5))
    (hn : 0 < N) (ha : 0 < a) (hx : x < 3/25) (w A Z : Fin m → ℝ) (b : ℝ) :
    Derivatives (total w A Z N y) (slopeB w A Z N y) (slopeX w A Z N y) a x b := by
  have hh (r : ℝ) (hr : r ∈ Icc a x) : r ∈ Ioo (0:ℝ) (3/25) :=
    ⟨ha.trans_le hr.1,hr.2.trans_lt hx⟩
  constructor
  · intro r hr v _
    apply HasDerivAt.fun_sum
    intro k _
    apply HasDerivAt.const_mul
    have hl := h.physical hy hn (hh r hr) (hh r hr) (A k) (v*Z k)
    have hu := (hasDerivAt_id' v).mul_const (Z k)
    rw [one_mul] at hu
    rw [mul_comm (Z k)]
    exact hl.comp v hu
  intro r hr v _
  exact HasDerivAt.fun_sum (u:=Finset.univ) fun k _ =>
    ((h.diagonal hy hn (hh r hr) (A k) (v*Z k)).const_mul (Z k)).const_mul (w k)

#print axioms Differentiates.rectangle

end Arc

end
end Landau.Sharp
