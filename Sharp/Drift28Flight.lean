module
public import Sharp.Drift28Rate
public import Sharp.Drift28Initial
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

open Landau.Velocity.Walk

namespace Delta.Gauge

open Turn

variable [NeZero d] {G : Gauge} {A : Scheme d} {T : ℝ} {k : Fin d}
    {F : ℝ → Scalar d} {K : Fin d → Fin d → ℝ → ℝ}

def fare (G : Gauge) (A : Scheme d) (μ : Measure (Space d)) (z v : Space d) (k : Fin d)
    (K : Fin d → Fin d → ℝ → ℝ) (t : ℝ) :=
  G.cost A t (Velocity.diagonal (tagLaw μ z 1 t)) + 2*G.H t * (∑ i, A.q t i) +
    extra k K (A.c t) t + 2*G.κ * Ray.change μ z v t (quad (A.q t)) 1

theorem continuous (h : G.Valid A T) (hv : Ready A k T) (hs : Standard μ)
    (hr : Rich μ) (hm : A.M = prescribed μ) {z : Space d} (v : Space d)
    (hx : Trace A (tagLaw μ z 1) k T K)
    (ha : 0 ≤ a) (hb : b ≤ T) (hn : 2 ≤ n)
    (hf : Running A.M a b (source hn A.q) F) :
    ContinuousOn (fun s => G.value A μ z v s (F s)) (Icc a b) := by
  have h₁ : ContinuousOn (fun s => Ray.expect μ z s (G.energy A s (F s))) (Icc a b) := by
    intro u hu
    obtain ⟨_,hj⟩ := energy_jet G h hv.valid hn hf ha hb hu
    exact hj.mean_cont hx.law (fun _ ht => ha.trans ht.1) hu
  rw [hm] at hf
  exact h₁.sub (continuousOn_const.mul (Ray.action_cont hv.valid.dim hs hr ha hn hf z v))

def velocity (G : Gauge) (A : Scheme d) (μ : Measure (Space d)) (z v : Space d)
    (t : ℝ) (f : Scalar d) :=
  Ray.expect μ z t (G.rate A t f) - 2*G.κ * Ray.change μ z v t (quad (A.q t)) 1

theorem step (h : G.Valid A T) (hv : Ready A k T) (hs : Standard μ)
    (hr : Rich μ) (hm : A.M = prescribed μ) {z : Space d} (v : Space d)
    (hx : Trace A (tagLaw μ z 1) k T K)
    (ha : 0 ≤ a) (hb : b ≤ T) (hn : 2 ≤ n)
    (hf : Running A.M a b (source hn A.q) F) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => G.value A μ z v s (F s)) (G.velocity A μ z v t (F t)) t ∧
    0 ≤ G.velocity A μ z v t (F t) + G.fare A μ z v k K t := by
  have ht' : t ∈ Ioc 0 T := ⟨ha.trans_lt ht.1,ht.2.le.trans hb⟩
  have hu : Icc a b ⊆ Ici 0 := fun _ hx => ha.trans hx.1
  have hj := h.transport hv.valid hn hf ha hb (Ioo_subset_Icc_self ht) ht'.1
  constructor
  · have hd := (hj.integrate hx.law hu (Ioo_subset_Icc_self ht) ht'.1).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    rw [hm] at hf
    exact hd.sub ((Ray.action_rate hv.valid.dim hs hr ha hn hf z v ht).const_mul _)
  have hh := bound G hv ht' hx (hf.1 t)
    (hx.law.integrable hj.poly.choose_spec _ ht'.1.le)
  unfold velocity fare Ray.expect
  linarith only [hh]

#print axioms step

end Delta.Gauge

end Dual

end
end Landau.Sharp
