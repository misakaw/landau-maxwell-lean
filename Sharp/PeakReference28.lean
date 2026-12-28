module
public import Sharp.PeakMass28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Peak

open Landau.Velocity.Atom Landau.Dynamics

variable {m : ℕ} {A : Cloud (Fin m) d}


variable {x : Point m d}

theorem Valid.size (hx : Valid x) : 0 < m := by
  by_contra! h
  obtain rfl := Nat.eq_zero_of_le_zero h
  simpa using hx.total

/-- Symmetrizing the energy columns produces an auxiliary standardized
law with the full intended temperature. Its first two moments, including
the missing covariance, determine the coefficients of the physical equation. -/
def reference (x : Point m d) : Measure (Space d) :=
  atomic (fun _ : Fin m × Bool => 1 / (2*(m:ℝ))) (fun p =>
    if p.2 then Real.sqrt (m:ℝ) • x.2 p.1 else -(Real.sqrt (m:ℝ) • x.2 p.1))

theorem ref_prob (hx : Valid x) : IsProbabilityMeasure (reference x) := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast hx.size
  refine atomic_prob (fun _ => by positivity) ?_ _
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

theorem ref_integral (x : Point m d) (φ : Space d → ℝ) :
    (∫ v, φ v ∂reference x) = ∑ k, (1/(2*(m:ℝ)) * φ (Real.sqrt (m:ℝ) • x.2 k)
      + 1/(2*(m:ℝ)) * φ (-(Real.sqrt (m:ℝ) • x.2 k))) := by
  rw [reference,integral_atomic (fun _ => by positivity), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

theorem ref_cov (hx : Valid x) (i j : Fin d) :
    rawMoment (reference x) i j = cov x i j := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast hx.size
  rw [rawMoment,ref_integral,cov]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,Pi.neg_apply,neg_mul_neg]
  field_simp
  nlinarith [congrArg (fun a => a * x.2 k i * x.2 k j) (Real.sq_sqrt hm.le)]

theorem ref_temp (hx : Valid x) (i : Fin d) :
    diagonal (reference x) i = temp x i := ref_cov hx i i

theorem ref_standard (hx : Valid x) : Standard (reference x) := by
  refine ⟨moments_of_weight (atomic_integrable _ _ _),ref_prob hx,?_,?_,?_⟩
  · intro i
    rw [firstMoment,ref_integral]
    exact Finset.sum_eq_zero fun _ _ => by rw [Pi.neg_apply]; ring
  · intro i j hij
    exact (ref_cov hx i j).trans (hx.diagonal i j hij)
  · simp only [ref_temp hx,hx.trace]

#print axioms ref_standard

end Peak

end
end Landau.Sharp
