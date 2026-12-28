module
public import Sharp.Coupon28Terminal
public import Sharp.Coupon28Poly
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

namespace Scheme

variable [NeZero d] {ι : Type*} [Fintype ι]
    {A : Cloud ι d} {S : Scheme d} {C : ℝ → ℝ} {P I : Space d}

theorem Terminal.price_bound (h : S.Terminal t A.p (tagFlow A) C) (hv : MomentFlow ν) (he : ν 0 = A.start)
    (ht : 0 < t) (hM : S.M = prescribed A.start) (hr : 0 ≤ S.u t)
    (hp : ∀ i, 0 < S.p t i)
    (hb : C t ≤ allowance A.start t (S.u t) (S.p t) P)
    (hm : ∀ k, Tails (tagFlow A k t)) (hd : ∀ k, Detect (tagFlow A k t))
    {u : ι → Scalar d} (hu : TagLogs A t u) (hi : ∀ i, tagInfo A u i ≤ I i) :
    2*S.u t*dissipationAt ν t ≤ price A.start t (S.u t) (S.p t) P I := by
  have hs : Standard A.start := he ▸ hv.normal 0 le_rfl
  apply le_trans _ (price_mono A.start t (S.u t) _ P hp hi)
  rw [← total_price hv.dim hs ht _ _ _ hp]
  have hh := h.gain A.total u
    (fun k => (hu k).1) (fun k => (hu k).2) hm hd _ (center_mean hv.dim hs ht.le)
    (linearPart A.start t (S.u t) (S.p t)) (basePart A.start t (S.u t) (S.p t))
  rw [hM,center_pool,tag_pool hv he ht] at hh
  exact (mul_le_mul_of_nonneg_left (gain_lower hv he ht hu) (by positivity :
    0 ≤ 2*S.u t)).trans (hh.trans (add_le_add hb le_rfl))

#print axioms Terminal.price_bound

end Scheme

namespace Turn

variable {S : Scheme d} {k : Fin d} {ι : Type*} [Fintype ι]
    {K : ι → Fin d → Fin d → ℝ → ℝ} {w : ι → ℝ} {ξ : ι → Curve d} {C : ℝ → ℝ}

theorem Ready.terminal (h : Ready S k t) (ht : 0 ≤ t) (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, Trace S (ξ i) k t (K i)) (hc : Costs S k t w ξ K C) :
    S.Terminal t w ξ C where
  dim := h.valid.dim
  prob i := (hv i).prob _ ht
  bound := h.polynomial ht hw hv hc

variable [NeZero d] {A : Cloud ι d} {P I : Space d}

theorem Ready.price (h : Ready S k t) (hv : MomentFlow ν) (he : ν 0 = A.start)
    (ht : 0 < t) (hM : S.M = prescribed A.start) (hr : 0 ≤ S.u t)
    (hl : ∀ i, Trace S (tagFlow A i) k t (K i))
    (hc : Costs S k t A.p (tagFlow A) K C)
    (hb : C t ≤ allowance A.start t (S.u t) (S.p t) P)
    (hm : ∀ i, Tails (tagFlow A i t)) (hd : ∀ i, Detect (tagFlow A i t))
    {u : ι → Scalar d} (hu : TagLogs A t u) (hi : ∀ i, tagInfo A u i ≤ I i) :
    2*S.u t*dissipationAt ν t ≤ Dual.price A.start t (S.u t) (S.p t) P I :=
  (h.terminal ht.le (fun i => (A.positive i).le) hl hc).price_bound hv he ht hM hr
    (h.valid.weights _ ⟨ht.le,le_rfl⟩) hb hm hd hu hi

#print axioms Ready.price

end Turn

end Dual

end
end Landau.Sharp
