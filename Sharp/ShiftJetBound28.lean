module
public import Sharp.ShiftJet28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom

namespace Jet

/-- Moment bounds after normalizing the sixth moment by the density. -/
structure Capped (u : Jet) (P L : ℝ) : Prop where
  val : |u.val| ≤ 8*P*L
  first : |u.first| ≤ 8*P*L^3
  second : |u.second| ≤ 8*P*L^5

structure Denom (p : Jet) (L : ℝ) : Prop where
  pos : 0 < p.val
  radius : 1 ≤ L
  first : |p.first| ≤ 2*p.val*L^2
  second : |p.second| ≤ 4*p.val*L^4

variable {p u v : Jet} {P L : ℝ}

private theorem term {a b c e : ℝ} (ha : |a| ≤ b) (hc : |c| ≤ e) :
    |a*c| ≤ b*e := by
  rw [abs_mul]
  exact mul_le_mul ha hc (abs_nonneg _) ((abs_nonneg _).trans ha)

private theorem plus {a b c e : ℝ} (ha : |a| ≤ b) (hc : |c| ≤ e) :
    |a+c| ≤ b+e := (abs_add_le _ _).trans (add_le_add ha hc)

private theorem minus {a b c e : ℝ} (ha : |a| ≤ b) (hc : |c| ≤ e) :
    |a-c| ≤ b+e := (abs_sub _ _).trans (add_le_add ha hc)

private theorem twice {a b : ℝ} (ha : |a| ≤ b) : |2*a| ≤ 2*b :=
  term (by norm_num) ha

theorem pair_val (hp : Denom p L) (hu : Capped u p.val L) (hv : Capped v p.val L) :
    |(u.pair v p).val| ≤ 64*p.val*L^2 := by
  change |u.val*v.val/p.val| ≤ _
  rw [abs_div,abs_of_pos hp.pos,div_le_iff₀ hp.pos]
  exact (term hu.val hv.val).trans_eq (by ring)

theorem pair_first (hp : Denom p L) (hu : Capped u p.val L) (hv : Capped v p.val L) :
    |(u.pair v p).first| ≤ 256*p.val*L^4 := by
  change |((u.first*v.val + u.val*v.first) - (u.pair v p).val*p.first)/p.val| ≤ _
  rw [abs_div,abs_of_pos hp.pos,div_le_iff₀ hp.pos]
  exact (minus (plus (term hu.first hv.val) (term hu.val hv.first))
    (term (pair_val hp hu hv) hp.first)).trans_eq (by ring)

theorem pair_second (hp : Denom p L) (hu : Capped u p.val L) (hv : Capped v p.val L) :
    |(u.pair v p).second| ≤ 1536*p.val*L^6 := by
  change |(u.second*v.val + 2*u.first*v.first + u.val*v.second -
    2*(u.pair v p).first*p.first - (u.pair v p).val*p.second)/p.val| ≤ _
  rw [abs_div,abs_of_pos hp.pos,div_le_iff₀ hp.pos]
  exact (minus (minus (plus (plus (term hu.second hv.val)
    (term (twice hu.first) hv.first)) (term hu.val hv.second))
    (term (twice (pair_first hp hu hv)) hp.first))
    (term (pair_val hp hu hv) hp.second)).trans_eq (by ring)

end Jet

#print axioms Jet.pair_second

end Shift

end
end Landau.Sharp
