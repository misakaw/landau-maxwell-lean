module
public import Sharp.PeakLaw28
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

def atomic {ι : Type} [Fintype ι] (p : ι → ℝ) (z : ι → Space d) : Measure (Space d) :=
  ∑ k, ENNReal.ofReal (p k) • Measure.dirac (z k)

variable {ι : Type} [Fintype ι] {p : ι → ℝ} {z : ι → Space d}

theorem atomic_prob (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k = 1) (z : ι → Space d) :
    IsProbabilityMeasure (atomic p z) := by
  constructor
  rw [atomic,← Measure.sum_fintype,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i),hs,ENNReal.ofReal_one]

theorem atomic_integrable (p : ι → ℝ) (z : ι → Space d) (φ : Space d → ℝ) :
    Integrable φ (atomic p z) := by
  rw [atomic,integrable_finsetSum_measure]
  exact fun i _ => (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

theorem integral_atomic (hp : ∀ k, 0 ≤ p k) (z : ι → Space d) (φ : Space d → ℝ) :
    (∫ v, φ v ∂atomic p z) = ∑ k, p k * φ (z k) := by
  rw [atomic, integral_finsetSum_measure
    (μ := fun i => ENNReal.ofReal (p i) • Measure.dirac (z i))
    (fun _ _ => (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_smul_measure,ENNReal.toReal_ofReal (hp i),smul_eq_mul,integral_dirac]

/-- The weak initial limit. A vanished weight contributes no atom here. -/
def origin (x : Point m d) := atomic x.1 (label x)

theorem origin_prob (hx : Valid x) : IsProbabilityMeasure (origin x) :=
  atomic_prob hx.nonneg hx.total _

theorem origin_second (x : Point m d) : SecondMoments (origin x) :=
  moments_of_weight (atomic_integrable _ _ _)

theorem center (hx : Valid x) (i : Fin d) : firstMoment (origin x) i = 0 := by
  rw [firstMoment,origin,integral_atomic hx.nonneg,← hx.centered i]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [label,Pi.smul_apply,smul_eq_mul]
  rcases (hx.nonneg k).eq_or_lt with h|h
  · simp [← h]
  · have he := (Real.sqrt_pos.mpr h).ne'
    field_simp
    rw [Real.sq_sqrt h.le]

/-- Each zero-mass column contributes a positive semidefinite rank-at-most-one
term to the difference between the temperature and the visible moment. -/
theorem covariance_split (hx : Valid x) (i j : Fin d) :
    rawMoment (origin x) i j + (∑ k, if x.1 k = 0 then x.2 k i*x.2 k j else 0) =
      cov x i j := by
  rw [rawMoment,origin,integral_atomic hx.nonneg,← Finset.sum_add_distrib,cov]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [label,Pi.smul_apply,smul_eq_mul]
  rcases (hx.nonneg k).eq_or_lt with h|h
  · simp [← h]
  · simp only [h.ne',↓reduceIte,add_zero]
    have he := (Real.sqrt_pos.mpr h).ne'
    field_simp
    rw [Real.sq_sqrt h.le]

#print axioms covariance_split

end Peak

end
end Landau.Sharp
