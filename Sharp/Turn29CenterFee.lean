module
public import Sharp.Turn29CenterSegment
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
    {A : Scheme d} {K : ι → Fin d → Fin d → ℝ → ℝ} {C P' : ℝ → ℝ}


def cost (G : Profile) (A : Scheme d) (μ : Measure (Space d)) (k : Fin d)
    (l P t : ℝ) (I : Space d) :=
  G.billAt A k t (clockTemp μ t) +
    (fee k (A.p t) (A.c t) (G.diff t) I + G.charge A k t +
      rent d (diffusivity μ k) l P (A.c t) t) +
    2*G.κ * (∑ i, A.q t i * Ray.Jpool μ k t i)

theorem pooled (G : Profile) (A : Scheme d) (hv : MomentFlow ν)
    (he : ν 0 = B.start) (hr : Rich B.start)
    {l : ℝ} (hl : ∀ i, i ≠ k → A.p t i = l) (P : ℝ) (ht : 0 < t) :
    (∑ i, B.p i * fareAt G A B i k P t) =
      cost G A B.start k l P t (tagInfo B (tagLogKernel B 0 t)) := by
  have hs : Standard B.start := he ▸ hv.normal 0 le_rfl
  unfold fareAt cost Profile.billAt priceAt
  have hh := pooled_bill B.total (fun i => Velocity.diagonal (tagFlow B i t))
    A.L (A.M t) (G.N A k t) (A.p t) (A.c t) (A.u t)
  rw [tag_pool hv he ht] at hh
  simp only [mul_add (B.p _),Finset.sum_add_distrib,mul_left_comm (B.p _) (2*G.κ)]
  rw [hh,pool_fee,← Finset.sum_mul,B.total,one_mul,pool_tax hv.dim hs hl,← Finset.mul_sum,
    Ray.pool_change_quad_eq_Jpool B hv.dim hs hr k (A.q t) t ht.le]

theorem account (h : A.Valid T) (hv : MomentFlow ν) (he : ν 0 = B.start) (hr : Rich B.start)
    {l P : ℝ → ℝ} (hl : ∀ t ∈ Ioc 0 T, ∀ i, i ≠ k → A.p t i = l t)
    {δ : ℝ} (hm : MinDiffusion B.start δ)
    (h₀ : G.toGauge.start (A.p 0) B.start k ≤ C 0)
    (hC : ContinuousOn C (Icc 0 T))
    (hD : ∀ s ∈ Ioc 0 T, ∃ r, HasDerivAt C r s ∧
      cost G A B.start k (l s) (P s) s (chordInfo B.start δ ((d:ℝ)/order d) s) ≤ r) :
    Account G A B k T P C := by
  have hs : Standard B.start := he ▸ hv.normal 0 le_rfl
  refine ⟨h₀,hC,fun s hs' => ?_⟩
  obtain ⟨r,hr',hh⟩ := hD s hs'
  refine ⟨r,hr',?_⟩
  rw [pooled G A hv he hr (hl s hs') _ hs'.1]
  have hfe := fee_mono (k:=k) h.dim (h.weights s (Ioc_subset_Icc_self hs') k).le
    (fun i _ => Delta.chord_bound hv.dim hs hm hs'.1 i) (A.c s) (G.diff s)
  refine le_trans ?_ hh
  unfold cost
  exact add_le_add (add_le_add le_rfl (add_le_add (add_le_add hfe le_rfl) le_rfl)) le_rfl

#print axioms pooled
#print axioms account

end Center
end Turn
end Dual
end
end Landau.Sharp
