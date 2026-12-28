module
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

variable {ι : Type*} [Fintype ι] {w : ι → ℝ}

theorem pooled_affine (hw : ∑ k, w k = 1) (v : ι → Space d) (a b : Space d) :
    (∑ k, w k * ∑ i, (a i + b i * v k i)) = ∑ i, (a i + b i * pool w v i) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pool,mul_add,mul_left_comm (w _) (b i),Finset.sum_add_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,hw,one_mul]

theorem pooled_bill (hw : ∑ k, w k = 1) (v : ι → Space d)
    (L : Fin d → Space d) (M N p : Space d) (c u : ℝ) :
    (∑ k, w k * bill L M N p c u (v k)) = bill L M N p c u (pool w v) := by
  let q := force L p c
  have h := pooled_affine hw v (fun i => p i*(c*M i+u*N i)^2/(2*M i))
    (fun i => (1/order d)*c^2/2*rowSq L p i)
  have g := pooled_affine hw v (fun i => q i*M i) (fun i => (1/order d)*others q i-2*q i)
  have he (k : ι) : w k * bill L M N p c u (v k) =
      w k * cost L M N p c u (v k) + 2*u*(w k*driftBill M q (v k)) := by
    unfold bill
    rw [mul_add,mul_left_comm (w k) (2*u)]
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum]
  exact congrArg₂ (· + ·) h (congrArg (2*u * ·) g)

theorem account_of_cost [NeZero d] {A : Cloud ι d} {S : Scheme d} {C : ℝ → ℝ}
    (hv : MomentFlow ν) (he : ν 0 = A.start) (T : ℝ)
    (h₀ : 0 ≤ C 0) (hc : ContinuousOn C (Icc 0 T))
    (hr : ∀ t ∈ Ioc 0 T, ∃ r, HasDerivAt C r t ∧ S.charge t (clockTemp A.start t) ≤ r) :
    S.Account T A.p (tagFlow A) C := by
  refine ⟨h₀,hc,fun t ht => ?_⟩
  obtain ⟨r,hr,hh⟩ := hr t ht
  refine ⟨r,hr,?_⟩
  unfold Scheme.charge
  rw [pooled_bill A.total (fun k => Velocity.diagonal (tagFlow A k t)),tag_pool hv he ht.1]
  exact hh

#print axioms account_of_cost

end Dual

end
end Landau.Sharp
