module
public import Sharp.Lift29HotPath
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

variable {A : Scheme d} {L : ℝ → ℝ} {W : ℝ → Form d} {H : ℝ → ℝ}

theorem others_cold (hp : ∀ i, i ≠ k → p i = l) :
    others p k = order d*l := by
  rw [← off_sum,← off_count k,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = k
  · simp [hi,off_diag]
  rw [hp i hi]

theorem prices (h : Ready A k T) (hl : ∀ t ∈ Ioc 0 T, ∀ i, i ≠ k → A.p t i = L t) :
    Prices A k T L := by
  refine ⟨hl,fun t ht => ?_⟩
  have hr : row A.L (A.p t) k = order d*L t := by
    rw [h.mask,← others_cold (hl t ht),← off_sum,row]
    apply Finset.sum_congr rfl
    intro i _
    simp [star,mul_comm]
  have he : Dual.drift A.L k = 2 := by
    have hq := order_pos h.valid.dim
    rw [Dual.drift,h.mask]
    simp only [star,true_or,ite_true,off_count]
    field_simp
    ring
  rw [Scheme.q,force,hr,he]
  have hq := order_pos h.valid.dim
  field_simp

theorem rate_inv (h : A.Valid T) (hp : Prices A k T L) (ht : t ∈ Ioc 0 T) :
    HasDerivAt (fun s => 1/A.p s k) ((growth A k L t-2)*(1/A.p t k)) t := by
  have hq := order_pos h.dim
  apply (h.adjoint t (Ioc_subset_Icc_self ht) k).congr_deriv
  rw [slope,others_cold (hp.cold t ht),growth]
  have hr := h.weights t (Ioc_subset_Icc_self ht) k
  field_simp
  ring

def coef (A : Scheme d) (k : Fin d) (P s : ℝ) :=
  P*Real.exp (2*s)*(1/A.p s k)

theorem coef_cont (h : A.Valid T) (P : ℝ) (k : Fin d) :
    ContinuousOn (coef A k P) (Icc 0 T) := by
  unfold coef
  exact (show ContinuousOn (fun s => P*Real.exp (2*s)) (Icc 0 T) by fun_prop).mul
    (fun t ht => (h.adjoint t ht k).continuousAt.continuousWithinAt)

theorem coef_rate (h : A.Valid T) (hp : Prices A k T L) (ht : t ∈ Ioc 0 T) (P : ℝ) :
    HasDerivAt (coef A k P) (growth A k L t*coef A k P t) t := by
  apply (((((hasDerivAt_id' t).const_mul 2).exp).const_mul P).mul (rate_inv h hp ht)).congr_deriv
  unfold coef
  ring

#print axioms prices
#print axioms coef_rate

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
