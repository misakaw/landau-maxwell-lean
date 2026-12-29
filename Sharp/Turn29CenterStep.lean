module
public import Sharp.Turn29CenterEst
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

namespace Turn

namespace Center
open Landau.Sharp.Dual.Turn.Frame
variable {d n : ℕ} {x z M p : Space d} {f : Scalar d} {i j k : Fin d}
  {ν : Curve d} {t s a b T r P : ℝ}

open SplitHeat

variable [NeZero d] {ι : Type*} [Fintype ι] {B : Cloud ι d} {G : Profile}
  {A : Scheme d} {K : Fin d → Fin d → ℝ → ℝ} {F : ℝ → Scalar d}

def priceAt (A : Scheme d) (B : Cloud ι d) (k : Fin d) (j : ι) (P t : ℝ) :=
  tax k (A.p t) (B.z j) P (A.c t) (spread d (diffusivity B.start k)) t

theorem debit_bound {j' : ι} (h : Ready A k T) (hv : Trace A (tagFlow B j') k T K)
    (hs : Standard B.start) (hm : A.M = prescribed B.start)
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k)
    (hF : Factors d) (ht : t ∈ Ioc 0 T)
    (hP : ∀ l, A.p t l ≤ P) (hf : Poly n f) :
    0 ≤ priceAt A B k j' P t + ∫ x, debit k (A.p t) (A.c t) f x ∂tagFlow B j' t := by
  have hu := restrict h.valid ht.2
  refine expenditure (H:=A.M) ⟨hu.dim,hF,hv.law,hv.prob, System.curve_zero _ _,
    hu.continuous_M,hu.positive,?_⟩ ht.1.le (h.valid.weights t (Ioc_subset_Icc_self ht)) hP hf (A.c t)
  intro s h
  rw [hm]
  exact contrast_bound hu.dim hs hk h.1

def fareAt (G : Profile) (A : Scheme d) (B : Cloud ι d) (j : ι) (k : Fin d) (P t : ℝ) :=
  G.billAt A k t (Velocity.diagonal (tagFlow B j t)) +
    (fee k (A.p t) (A.c t) (G.diff t) (info (tagLogKernel B 0 t j)) +
      G.charge A k t + priceAt A B k j P t) +
    2*G.κ * Ray.change B.start (B.z j) (Shift.off k (B.z j)) t (quad (A.q t)) 1

theorem step (h : G.Valid A T) (hv : Ready A k T) (hs : Standard B.start)
    (hr : Rich B.start) (hm : A.M = prescribed B.start) (j : ι)
    (hx : Trace A (tagFlow B j) k T K)
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k)
    (hF : Factors d) (hP : ∀ l, A.p t l ≤ P)
    (ha : 0 ≤ a) (hb : b ≤ T) (hn : 2 ≤ n)
    (hf : Running A.M a b (source hn A.q) F) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => G.value A B.start (B.z j) (Shift.off k (B.z j)) k s (F s))
      (G.velocity A B.start (B.z j) (Shift.off k (B.z j)) k t (F t)) t ∧
    0 ≤ G.velocity A B.start (B.z j) (Shift.off k (B.z j)) k t (F t) +
      fareAt G A B j k P t := by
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
    (fun i _ {_} {_} hg => Profile.actual hv.valid.dim hs hr ht'.1 j i hg) (hf.1 t)
    (debit_bound hv hx hs hm hk hF ht' hP (hf.1 t))
    (hx.law.integrable hj.poly.choose_spec _ ht'.1.le)
  unfold Profile.velocity fareAt Ray.expect
  unfold tagFlow at hh ⊢
  linarith only [hh]

#print axioms step

end Center
end Turn
end Dual
end
end Landau.Sharp
