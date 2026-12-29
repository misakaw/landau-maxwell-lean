module
public import Sharp.Lift29HotPath
public import Sharp.Turn29CoolingTerminal
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat
namespace Hot
open Turn
variable {d n m : ℕ} {x z M p : Space d} {f g : Scalar d} {i j k : Fin d}
  {ν : Curve d} {μ : Measure (Space d)} {t s a b T r P l c v u : ℝ}

open Turn.Center

variable [NeZero d] {ι : Type*} [Fintype ι] {B : Cloud ι d} {G : Profile}
  {A : Scheme d} {K : Fin d → Fin d → ℝ → ℝ} {F : ℝ → Scalar d}
  {L : ℝ → ℝ} {R : Path d}

theorem step (h : G.Valid A T) (h₀ : G.κ = 0)
    (hv : Ready A k T) (hs : Standard B.start)
    (hr : Rich B.start) (hm : A.M = prescribed B.start) (j : ι)
    (hx : Trace A (tagFlow B j) k T K)
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k)
    (hP : ∀ l, A.p t l ≤ P) (hL : Prices A k T L)
    (hp : R.Valid A (tagFlow B j) k T L)
    (ha : 0 ≤ a) (hb : b ≤ T) {hn : 2 ≤ n}
    (hf : Running A.M a b (input hn A k R) F) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => amount G A (tagFlow B j) k R s (F s))
      (speed G A (tagFlow B j) k R (L t) t (F t)) t ∧
    0 ≤ speed G A (tagFlow B j) k R (L t) t (F t) + Cooling.fareAt G A B j k P t := by
  refine ⟨amount_rate h hv hx hp ha hb hf ht,?_⟩
  have ht' : t ∈ Ioc 0 T := ⟨ha.trans_lt ht.1,ht.2.le.trans hb⟩
  have hu := Ioc_subset_Icc_self ht'
  have hj := transport h hv.valid k hu (z:=push A k R.e t) (hf.2 t (Ioo_subset_Icc_self ht))
  have he : Integrable (G.rate A k t (F t)) (tagFlow B j t) := by
    have h₁ := hx.law.integrable hj.poly.choose_spec _ ht'.1.le
    have h₂ := hx.law.integrable (kick_poly (A.p t) (push A k R.e t) (A.u t) (hf.1 t))
      t ht'.1.le
    refine (h₁.sub h₂).congr (ae_of_all _ ?_)
    intro x
    simp only [Pi.sub_apply,add_sub_cancel_right]
  have hh := local_bound h hv ht' hx (hr.tail (B.z j) t ht'.1)
    (I:=info (tagLogKernel B 0 t j))
    (fun i _ {_} {_} hg => Profile.actual hv.valid.dim hs hr ht'.1 j i hg)
    (hp.capacity t ht') (hL.cold t ht') (hL.hot t ht') (hf.1 t) (hp.off t hu)
    (Cooling.debit_bound hv hx hs hm hk (factors hv.valid.dim) ht' hP (hf.1 t)) he
  simp only [speed,push,Cooling.fareAt,h₀,mul_zero,zero_mul,add_zero]
  linarith only [hh]

#print axioms step

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
