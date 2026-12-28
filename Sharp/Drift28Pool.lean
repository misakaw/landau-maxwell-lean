module
public import Sharp.Drift28Poly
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
    {ι : Type*} [Fintype ι] {B : Cloud ι d} {C : ℝ → ℝ}

/-- A cost computed from the diagonal second moments. -/
def due (G : Gauge) (A : Scheme d) (μ : Measure (Space d)) (k : Fin d) (p : Space d)
    (T t : ℝ) :=
  G.cost A t (clockTemp μ t) + 2*G.H t * (∑ i, A.q t i) +
    extra k (provision μ p T (Velocity.diagonal μ)) (A.c t) t +
    2*G.κ * (∑ i, A.q t i * Ray.Jpool μ k t i)

theorem pooled (G : Gauge) (A : Scheme d) (hv : MomentFlow ν)
    (he : ν 0 = B.start) (hr : Rich B.start) (k : Fin d) (p : Space d)
    (T : ℝ) (ht : 0 < t) :
    (∑ i, B.p i * G.fare A B.start (B.z i) (Shift.off k (B.z i)) k
      (provision B.start p T (vSq (B.z i))) t) = G.due A B.start k p T t := by
  have hs : Standard B.start := he ▸ hv.normal 0 le_rfl
  unfold fare due cost
  have hh := pooled_bill B.total (fun i => Velocity.diagonal (tagFlow B i t))
    A.L (A.M t) (G.N A t) (A.p t) (A.c t) (A.u t)
  rw [tag_pool hv he ht] at hh
  simp only [tagFlow] at hh
  simp only [mul_add,Finset.sum_add_distrib,mul_left_comm (B.p _) (2*G.κ)]
  rw [hh,← Finset.sum_mul,B.total,one_mul,pool_extra,← Finset.mul_sum,
    Ray.pool_change_quad_eq_Jpool B hv.dim hs hr k (A.q t) t ht.le]

theorem account (hv : MomentFlow ν) (he : ν 0 = B.start) (hr : Rich B.start)
    {p : Space d} (h₀ : G.start (A.p 0) B.start k ≤ C 0)
    (hC : ContinuousOn C (Icc 0 T))
    (hD : ∀ s ∈ Ioc 0 T, ∃ r, HasDerivAt C r s ∧ G.due A B.start k p T s ≤ r) :
    G.Account A B k T (fun i => provision B.start p T (vSq (B.z i))) C := by
  refine ⟨h₀,hC,fun s hs => ?_⟩
  obtain ⟨r,hr',hh⟩ := hD s hs
  exact ⟨r,hr',le_trans (pooled G A hv he hr k p T hs.1).le hh⟩

#print axioms account

end Delta.Gauge

end Dual

end
end Landau.Sharp
