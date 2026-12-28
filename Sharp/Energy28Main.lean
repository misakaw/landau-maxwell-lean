module
public import Sharp.Energy28Gain
public import Sharp.Energy28Project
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

def allowance (μ : Measure (Space d)) (t r : ℝ) (p P : Space d) :=
  ∑ i, p i * (P i + floorCost μ t r i)

def price (μ : Measure (Space d)) (t r : ℝ) (p P I : Space d) :=
  ∑ i, (2*coef μ t r i + (p i * P i + (1/p i)*(I i-1/clockVar μ t i)))

theorem total_price (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (I P p : Space d) (hp : ∀ i, 0 < p i) (r : ℝ) :
    allowance μ t r p P +
      balance (prescribed μ t) p (linearPart μ t r p) (basePart μ t r p)
      I (clockTemp μ t) (meanSq μ t) r = price μ t r p P I := by
  rw [balance_project hd hs ht _ _ hp]
  unfold price allowance
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem price_mono (μ : Measure (Space d)) (t r : ℝ) (p P : Space d)
    (hp : ∀ i, 0 < p i) {I I' : Space d} (hI : ∀ i, I i ≤ I' i) :
    price μ t r p P I ≤ price μ t r p P I' :=
  Finset.sum_le_sum fun i _ => add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_sub (hI i) le_rfl)
      (one_div_pos.mpr (hp i)).le))

namespace Scheme

variable [NeZero d] {ι : Type*} [Fintype ι]
    {A : Cloud ι d} {S : Scheme d} {C : ℝ → ℝ} {P I : Space d}

/-- The upper estimate refers to the actual entropy production of the
moment flow. The law, density, integrability and scalar cost obligations
are stated separately so they can each be discharged for physical data. -/
theorem Valid.price_bound (h : S.Valid t) (hv : MomentFlow ν) (he : ν 0 = A.start)
    (ht : 0 < t) (hM : S.M = prescribed A.start) (hr : 0 ≤ S.u t)
    (hl : ∀ k, S.Trace (tagFlow A k) t)
    (hc : S.Account t A.p (tagFlow A) C)
    (hb : C t ≤ allowance A.start t (S.u t) (S.p t) P)
    (hm : ∀ k, Tails (tagFlow A k t)) (hd : ∀ k, Detect (tagFlow A k t))
    {u : ι → Scalar d} (hu : TagLogs A t u) (hi : ∀ i, tagInfo A u i ≤ I i) :
    2*S.u t*dissipationAt ν t ≤ price A.start t (S.u t) (S.p t) P I := by
  have hs : Standard A.start := he ▸ hv.normal 0 le_rfl
  have hp := h.weights t ⟨ht.le,le_rfl⟩
  apply le_trans _ (price_mono A.start t (S.u t) _ P hp hi)
  rw [← total_price hv.dim hs ht _ _ _ hp]
  have hh := h.gain ht.le (fun k => (A.positive k).le) A.total hl hc u
    (fun k => (hu k).1) (fun k => (hu k).2) hm hd _ (center_mean hv.dim hs ht.le)
    (linearPart A.start t (S.u t) (S.p t)) (basePart A.start t (S.u t) (S.p t))
  rw [hM,center_pool,tag_pool hv he ht] at hh
  exact (mul_le_mul_of_nonneg_left (gain_lower hv he ht hu) (by positivity :
    0 ≤ 2*S.u t)).trans (hh.trans (add_le_add hb le_rfl))

#print axioms Valid.price_bound

end Scheme

end Dual

end
end Landau.Sharp
