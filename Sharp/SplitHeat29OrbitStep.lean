module
public import Sharp.SplitHeat29OrbitFlight
public import Sharp.SplitHeat29OrbitSmooth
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

namespace Orbit

open Landau.Velocity.Walk

variable [NeZero d] {G : Profile} {A : Scheme d} {T : ℝ}
    {ι : Type*} [Fintype ι] {B : Cloud ι d} {C : ℝ → ℝ}

variable {F : ℝ → Scalar d} {K : Fin d → Fin d → ℝ → ℝ}

theorem step (h : G.Valid A T) (hv : Ready A k T) (hs : Standard B.start)
    (hr : Rich B.start) (hm : A.M = prescribed B.start) (j : ι)
    (hx : Trace A (tagFlow B j) k T K)
    (ha : 0 ≤ a) (hb : b ≤ T) (hn : 2 ≤ n)
    (hf : Running A.M a b (source hn A.q) F) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => value G A B.start (B.z j) (Shift.off k (B.z j)) k s (F s))
      (velocity G A B.start (B.z j) (Shift.off k (B.z j)) k t (F t)) t ∧
    0 ≤ velocity G A B.start (B.z j) (Shift.off k (B.z j)) k t (F t) +
      fare G A B j k t := by
  have ht' : t ∈ Ioc 0 T := ⟨ha.trans_lt ht.1,ht.2.le.trans hb⟩
  have hu : Icc a b ⊆ Ici 0 := fun _ hx => ha.trans hx.1
  have hj := transport h hv hn hf ha hb (Ioo_subset_Icc_self ht)
  constructor
  · have hd := (hj.integrate hx.law hu (Ioo_subset_Icc_self ht) ht'.1).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    rw [hm] at hf
    refine (hd.sub ((Ray.action_rate hv.valid.dim hs hr ha hn hf (B.z j)
      (Shift.off k (B.z j)) ht).const_mul _)).congr_of_eventuallyEq ?_
    rw [← hm] at hf
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs'
    exact eq_value h hv _ hx ha hb hn hf hs'
  have hh := bound h hv ht' hx (hr.tail (B.z j) t ht'.1)
    (I:=info (tagLogKernel B 0 t j))
    (fun i _ {_} {_} hg => Profile.actual hv.valid.dim hs hr ht'.1 j i hg) (hf.1 t)
    (hx.law.integrable hj.poly.choose_spec _ ht'.1.le)
  unfold velocity fare Ray.expect
  unfold tagFlow at hh ⊢
  linarith only [hh]

theorem total_zero (h : G.Valid A T) (hv : A.Valid T) (ht : 0 ≤ T) (B : Cloud ι d)
    (hc : G.toGauge.start (A.p 0) B.start k ≤ C 0) (f : ι → Scalar d)
    (hf : ∀ i, Poly n (f i)) :
    0 ≤ total G A B k C 0 f := by
  have he := Profile.total_zero h hv ht B hc f hf
  simpa only [total,value,hv.initial,zero_mul,add_zero,Profile.total] using he

#print axioms step
#print axioms total_zero

end Orbit

end SplitHeat
end Dual
end
end Landau.Sharp
