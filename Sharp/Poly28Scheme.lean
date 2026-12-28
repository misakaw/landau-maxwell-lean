module
public import Sharp.Poly28Bill
public import Sharp.Poly28Chain
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

/-- All parameters in the comparison are deterministic. The force in
the transported polynomial is fixed once the mask, the clock and the
dual weights have been selected. -/
structure Scheme (d : ℕ) where
  L : Fin d → Space d
  M : ℝ → Space d
  N : ℝ → Space d
  p : ℝ → Space d
  u : ℝ → ℝ
  c : ℝ → ℝ

namespace Scheme

variable (A : Scheme d) {T : ℝ} {F : ℝ → Scalar d}

def q (t : ℝ) := force A.L (A.p t) (A.c t)
def energy (t : ℝ) (f : Scalar d) := budget (A.M t) (A.p t) (A.u t) f
def charge (t : ℝ) (v : Space d) := bill A.L (A.M t) (A.N t) (A.p t) (A.c t) (A.u t) v

structure Valid (T : ℝ) : Prop where
  dim : 2 ≤ d
  mask : ∀ i, A.L i i = 0
  initial : A.u 0 = 0
  matrix : ∀ t ∈ Icc 0 T, ∀ i, HasDerivAt (fun t => A.M t i) (A.N t i) t
  positive : ∀ t ∈ Ioc 0 T, ∀ i, 0 < A.M t i
  weights : ∀ t ∈ Icc 0 T, ∀ i, 0 < A.p t i
  adjoint : ∀ t ∈ Icc 0 T, ∀ i,
    HasDerivAt (fun t => 1/A.p t i) (slope (A.p t) i) t
  clock : ∀ t ∈ Icc 0 T, HasDerivAt A.u (A.c t) t
  speed : ContinuousOn A.c (Icc 0 T)

variable {A}

theorem Valid.continuous_M (h : A.Valid T) (i : Fin d) :
    ContinuousOn (fun t => A.M t i) (Icc 0 T) :=
  fun t ht => (h.matrix t ht i).continuousAt.continuousWithinAt

theorem Valid.continuous_p (h : A.Valid T) (i : Fin d) :
    ContinuousOn (fun t => A.p t i) (Icc 0 T) := by
  have hc : ContinuousOn (fun t => 1/A.p t i) (Icc 0 T) :=
    fun t ht => (h.adjoint t ht i).continuousAt.continuousWithinAt
  have hi : ContinuousOn (fun t => (1/A.p t i)⁻¹) (Icc 0 T) :=
    hc.inv₀ (fun t ht => (one_div_pos.mpr (h.weights t ht i)).ne')
  simpa using hi

theorem Valid.continuous_q (h : A.Valid T) (i : Fin d) :
    ContinuousOn (fun t => A.q t i) (Icc 0 T) := by
  have hr : ContinuousOn (fun t => row A.L (A.p t) i) (Icc 0 T) :=
    continuousOn_finsetSum _ fun j _ => (h.continuous_p j).mul continuousOn_const
  exact h.speed.mul ((continuousOn_const.mul hr).sub
    ((h.continuous_p i).mul continuousOn_const))

theorem Valid.transport (h : A.Valid T) (hn : 2 ≤ n)
    (hf : Running A.M a b (source hn A.q) F) (ha : 0 ≤ a) (hb : b ≤ T)
    (ht : t ∈ Icc a b) :
    Change (A.M t) (Icc a b) t (fun s => A.energy s (F s))
      (work (A.M t) (A.N t) (A.p t) (A.q t) (A.c t) (A.u t) (F t)) := by
  have hu := Icc_subset_Icc ha hb ht
  exact move_all (q:=A.q t) (h:=hf.2 t ht)
    (fun i => (h.matrix t hu i).hasDerivWithinAt)
    (fun i => (h.adjoint t hu i).hasDerivWithinAt)
    (h.clock t hu).hasDerivWithinAt

#print axioms Valid.transport

end Scheme

end Dual

end
end Landau.Sharp
