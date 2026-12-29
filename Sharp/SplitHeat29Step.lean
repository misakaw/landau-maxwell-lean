module
public import Sharp.SplitHeat29Flight
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular
variable {n m l : ℕ} {f g : Space d → ℝ} {i j k : Fin d}

namespace SplitHeat
open Turn

open Landau.Velocity.Walk

namespace Profile

variable [NeZero d] {G : Profile} {A : Scheme d} {T : ℝ}
    {ι : Type*} [Fintype ι] {B : Cloud ι d} {C : ℝ → ℝ}

variable {F : ℝ → Scalar d} {K : Fin d → Fin d → ℝ → ℝ}

theorem step (h : G.Valid A T) (hv : Ready A k T) (hs : Standard B.start)
    (hr : Rich B.start) (hm : A.M = prescribed B.start) (j : ι)
    (hx : Trace A (tagFlow B j) k T K)
    (ha : 0 ≤ a) (hb : b ≤ T) (hn : 2 ≤ n)
    (hf : Running A.M a b (source hn A.q) F) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => G.value A B.start (B.z j) (Shift.off k (B.z j)) k s (F s))
      (G.velocity A B.start (B.z j) (Shift.off k (B.z j)) k t (F t)) t ∧
    0 ≤ G.velocity A B.start (B.z j) (Shift.off k (B.z j)) k t (F t) +
      G.fare A B j k K t := by
  have ht' : t ∈ Ioc 0 T := ⟨ha.trans_lt ht.1,ht.2.le.trans hb⟩
  have hu : Icc a b ⊆ Ici 0 := fun _ hx => ha.trans hx.1
  have hj := h.transport hv.valid k hn hf ha hb (Ioo_subset_Icc_self ht)
  constructor
  · have hd := (hj.integrate hx.law hu (Ioo_subset_Icc_self ht) ht'.1).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    rw [hm] at hf
    exact hd.sub ((Ray.action_rate hv.valid.dim hs hr ha hn hf (B.z j)
      (Shift.off k (B.z j)) ht).const_mul _)
  have hh := bound h hv ht' hx (hr.tail (B.z j) t ht'.1)
    (I:=info (tagLogKernel B 0 t j))
    (fun i _ {_} {_} hg => actual hv.valid.dim hs hr ht'.1 j i hg) (hf.1 t)
    (hx.law.integrable hj.poly.choose_spec _ ht'.1.le)
  unfold velocity fare Ray.expect
  unfold tagFlow at hh ⊢
  linarith only [hh]

def total (G : Profile) (A : Scheme d) (B : Cloud ι d) (k : Fin d)
    (C : ℝ → ℝ) (t : ℝ) (f : ι → Scalar d) :=
  C t + ∑ i, B.p i * G.value A B.start (B.z i) (Shift.off k (B.z i)) k t (f i)

theorem total_zero (h : G.Valid A T) (hv : A.Valid T) (ht : 0 ≤ T) (B : Cloud ι d)
    (hc : G.toGauge.start (A.p 0) B.start k ≤ C 0) (f : ι → Scalar d)
    (hf : ∀ i, Poly n (f i)) :
    0 ≤ G.total A B k C 0 f := by
  have he := Delta.Gauge.total_zero h.toValid hv ht B hc f hf
  simpa only [total,value,h.zero,Delta.Gauge.total,Delta.Gauge.value] using he

#print axioms step
#print axioms total_zero
end Profile

end SplitHeat
end Dual
end
end Landau.Sharp
