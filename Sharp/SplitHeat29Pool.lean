module
public import Sharp.SplitHeat29Poly
public import Sharp.SplitHeat29Average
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

def due (G : Profile) (A : Scheme d) (μ : Measure (Space d)) (k : Fin d) (p : Space d)
    (T t : ℝ) (I : Space d) :=
  G.billAt A k t (clockTemp μ t) +
    G.turnAt A k t I (provision μ p T (Velocity.diagonal μ)) +
    2*G.κ * (∑ i, A.q t i * Ray.Jpool μ k t i)

theorem pooled (G : Profile) (A : Scheme d) (hv : MomentFlow ν)
    (he : ν 0 = B.start) (hr : Rich B.start) (k : Fin d) (p : Space d)
    (T : ℝ) (ht : 0 < t) :
    (∑ i, B.p i * G.fare A B i k (provision B.start p T (vSq (B.z i))) t) =
      G.due A B.start k p T t (tagInfo B (tagLogKernel B 0 t)) := by
  have hs : Standard B.start := he ▸ hv.normal 0 le_rfl
  unfold fare due billAt turnAt
  have hh := pooled_bill B.total (fun i => Velocity.diagonal (tagFlow B i t))
    A.L (A.M t) (G.N A k t) (A.p t) (A.c t) (A.u t)
  rw [tag_pool hv he ht] at hh
  simp only [mul_add,Finset.sum_add_distrib,mul_left_comm (B.p _) (2*G.κ)]
  rw [hh,pool_fee,← Finset.sum_mul,B.total,one_mul,pool_extra,← Finset.mul_sum,
    Ray.pool_change_quad_eq_Jpool B hv.dim hs hr k (A.q t) t ht.le]

omit [NeZero d] in
theorem due_mono (G : Profile) (h : A.Valid T) (ht : t ∈ Ioc 0 T)
    (μ : Measure (Space d)) (p : Space d) {I I' : Space d} (hi : ∀ i, i ≠ k → I i ≤ I' i) :
    G.due A μ k p T t I ≤ G.due A μ k p T t I' := by
  have hf := fee_mono h.dim (h.weights t (Ioc_subset_Icc_self ht) k).le hi (A.c t) (G.diff t)
  exact add_le_add (add_le_add le_rfl (add_le_add (add_le_add hf le_rfl) le_rfl)) le_rfl

theorem account (h : A.Valid T) (hv : MomentFlow ν) (he : ν 0 = B.start) (hr : Rich B.start)
    {p : Space d} {δ : ℝ} (hm : MinDiffusion B.start δ)
    (h₀ : G.toGauge.start (A.p 0) B.start k ≤ C 0)
    (hC : ContinuousOn C (Icc 0 T))
    (hD : ∀ s ∈ Ioc 0 T, ∃ r, HasDerivAt C r s ∧
      G.due A B.start k p T s (chordInfo B.start δ ((d:ℝ)/order d) s) ≤ r) :
    G.Account A B k T (fun i => provision B.start p T (vSq (B.z i))) C := by
  have hs : Standard B.start := he ▸ hv.normal 0 le_rfl
  refine ⟨h₀,hC,fun s hs' => ?_⟩
  obtain ⟨r,hr',hh⟩ := hD s hs'
  refine ⟨r,hr',?_⟩
  rw [pooled G A hv he hr k p T hs'.1]
  exact (due_mono G h hs' _ _ (fun i _ => Delta.chord_bound hv.dim hs hm hs'.1 i)).trans hh

#print axioms pooled
#print axioms account
end Profile

end SplitHeat
end Dual
end
end Landau.Sharp
