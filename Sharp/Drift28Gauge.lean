module
public import Sharp.Drift28Move
public import Sharp.Coupon28Rate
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

namespace Delta

open Turn

/-- A scalar heat perturbation and a constant multiplier for the
derivative in the direction of the initial label. -/
structure Gauge where
  H : ℝ → ℝ
  D : ℝ → ℝ
  κ : ℝ

namespace Gauge

variable (G : Gauge) (A : Scheme d) {T : ℝ} {F : ℝ → Scalar d}

structure Valid (T : ℝ) : Prop where
  initial : G.H 0 = 0
  derivative : ∀ t ∈ Icc 0 T, HasDerivAt G.H (G.D t) t
  positive : ∀ t ∈ Ioc 0 T, 0 < A.u t

def N (t : ℝ) := offset (A.N t) (A.u t) (G.D t + 2*G.H t)

def energy (t : ℝ) (f : Scalar d) (x : Space d) :=
  A.energy t f x - 2*G.H t * lap f x

def cost (t : ℝ) (v : Space d) :=
  bill A.L (A.M t) (G.N A t) (A.p t) (A.c t) (A.u t) v

def rate (t : ℝ) (f : Scalar d) (x : Space d) :=
  work (A.M t) (G.N A t) (A.p t) (A.q t) (A.c t) (A.u t) f x -
    2*G.H t * ∑ i, A.q t i

variable {G A}

theorem Valid.transport (h : G.Valid A T) (hv : A.Valid T) (hn : 2 ≤ n)
    (hf : Running A.M a b (source hn A.q) F) (ha : 0 ≤ a) (hb : b ≤ T)
    (ht : t ∈ Icc a b) (hp : 0 < t) :
    Change (A.M t) (Icc a b) t (fun s => G.energy A s (F s)) (G.rate A t (F t)) := by
  have hu := Icc_subset_Icc ha hb ht
  have hj := (Delta.transport (q:=A.q t) hv.dim (hf.2 t ht)).scale
    ((h.derivative t hu).hasDerivWithinAt.const_mul 2)
  have he := (hv.transport hn hf ha hb ht).sub hj
  unfold rate N
  simp_rw [← work_offset _ _ _ _ _ _ _ _ (h.positive t ⟨hp,hu.2⟩).ne']
  exact he

theorem energy_jet (G : Gauge) (h : G.Valid A T) (hv : A.Valid T) (hn : 2 ≤ n)
    (hf : Running A.M a b (source hn A.q) F) (ha : 0 ≤ a) (hb : b ≤ T)
    (ht : t ∈ Icc a b) :
    ∃ g, Jet (Icc a b) t (fun s => G.energy A s (F s)) g := by
  obtain ⟨_,hj,_⟩ := hv.transport hn hf ha hb ht
  obtain ⟨_,hk,_⟩ := Delta.transport (q:=A.q t) hv.dim (hf.2 t ht)
  exact ⟨_,hj.sub (hk.scale ((h.derivative _ (Icc_subset_Icc ha hb ht)).hasDerivWithinAt.const_mul 2))⟩

#print axioms Valid.transport
#print axioms energy_jet

end Gauge
end Delta

end Dual

end
end Landau.Sharp
