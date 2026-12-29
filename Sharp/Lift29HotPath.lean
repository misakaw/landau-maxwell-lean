module
public import Sharp.Lift29HotPair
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

/-- Scalar data attached to one initial point. The extra primitive is
kept inside this branch, so the unshifted cloud account can be reused. -/
structure Path (d : ℕ) where
  W : ℝ → Form d
  e : ℝ → Space d
  variance : ℝ → ℝ
  paid : ℝ → ℝ

structure Prices (A : Scheme d) (k : Fin d) (T : ℝ) (L : ℝ → ℝ) : Prop where
  cold : ∀ t ∈ Ioc 0 T, ∀ i, i ≠ k → A.p t i = L t
  hot : ∀ t ∈ Ioc 0 T, A.q t k = A.c t*(L t-2*A.p t k)

structure Path.Valid (P : Path d) (A : Scheme d) (ν : Curve d) (k : Fin d) (T : ℝ)
    (L : ℝ → ℝ) : Prop where
  eqn : Equation P.W A.M ν k P.e (growth A k L) T
  capacity : ∀ t ∈ Ioc 0 T, Capacity (ν t) (P.W t) (P.variance t)
  off : ∀ t ∈ Icc 0 T, P.e t k = 0
  continuous : ∀ i, ContinuousOn (fun s => P.e s i) (Icc 0 T)
  init : P.paid 0 = 0
  cont : ContinuousOn P.paid (Icc 0 T)
  rate : ∀ t ∈ Ioc 0 T, HasDerivAt P.paid
    (addedRate A (ν t) (P.W t) k t (L t) (P.variance t) (P.e t)) t

variable {G : Profile} {A : Scheme d} {F : ℝ → Scalar d} {L : ℝ → ℝ} {R : Path d}
    {K : Fin d → Fin d → ℝ → ℝ}

def amount (G : Profile) (A : Scheme d) (ν : Curve d) (k : Fin d) (R : Path d)
    (t : ℝ) (f : Scalar d) :=
  (∫ x, G.energy A k t f x ∂ν t) - 2*R.W t (D k f) + R.paid t

def speed (G : Profile) (A : Scheme d) (ν : Curve d) (k : Fin d) (R : Path d)
    (l t : ℝ) (f : Scalar d) :=
  (∫ x, G.rate A k t f x + kick (A.p t) (push A k R.e t) (A.u t) f x ∂ν t) -
    2*pairRate A (ν t) (R.W t) k t l (R.e t) f +
    addedRate A (ν t) (R.W t) k t l (R.variance t) (R.e t)

def input (hn : 2 ≤ n) (A : Scheme d) (k : Fin d) (R : Path d) :=
  affine hn A.q (push A k R.e)

theorem input_cont {ι : Type*} [Fintype ι] (hv : A.Valid T) (hr : R.Valid A ν k T L)
    (hn : 2 ≤ n) (B : Module.Basis ι ℝ (Trial d n)) :
    ContinuousOn (fun s => B.equivFun (input hn A k R s)) (Icc 0 T) :=
  affine_cont hn hv.continuous_q
    (fun i => (continuousOn_const.mul (hv.continuous_p k)).mul (hr.continuous i)) B

theorem amount_cont (h : G.Valid A T) (hv : Ready A k T)
    (hx : Trace A ν k T K) (hr : R.Valid A ν k T L)
    (ha : 0 ≤ a) (hb : b ≤ T) {hn : 2 ≤ n}
    (hf : Running A.M a b (input hn A k R) F) :
    ContinuousOn (fun s => amount G A ν k R s (F s)) (Icc a b) := by
  intro t ht
  have hs := Icc_subset_Icc ha hb
  have hu : Icc a b ⊆ Ici 0 := fun _ hx => ha.trans hx.1
  obtain ⟨_,hj,_⟩ := transport h hv.valid k (hs ht)
    (z:=push A k R.e t) (hf.2 t ht)
  have hw := continuous_form (W:=R.W)
    (fun {_} {_} hp => (hr.eqn.cont hp).mono hs) ((hf.2 t ht).dx k) ht
  exact ((hj.mean_cont hx.law hu ht).sub (continuousWithinAt_const.mul hw)).add
    (hr.cont.mono hs t ht)

theorem amount_rate (h : G.Valid A T) (hv : Ready A k T)
    (hx : Trace A ν k T K) (hr : R.Valid A ν k T L)
    (ha : 0 ≤ a) (hb : b ≤ T) {hn : 2 ≤ n}
    (hf : Running A.M a b (input hn A k R) F) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => amount G A ν k R s (F s))
      (speed G A ν k R (L t) t (F t)) t := by
  have ht' : t ∈ Ioc 0 T := ⟨ha.trans_lt ht.1,ht.2.le.trans hb⟩
  have hs := Ioc_subset_Icc_self ht'
  have hu : Icc a b ⊆ Ici 0 := fun _ hx => ha.trans hx.1
  have hj := transport h hv.valid k hs (z:=push A k R.e t) (hf.2 t (Ioo_subset_Icc_self ht))
  have hh := move_pair hv.valid.dim hr.eqn ht' (hf.2 t (Ioo_subset_Icc_self ht)) (hr.off _ hs)
  have he := (hj.integrate hx.law hu (Ioo_subset_Icc_self ht) ht'.1).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  exact (he.sub ((hh.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).const_mul 2)).add (hr.rate t ht')

#print axioms amount_cont
#print axioms amount_rate

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
