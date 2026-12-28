module
public import Sharp.TagSupport
public import Sharp.MovingInterpolate28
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


/-- Coordinates for configurations whose labels may diverge.
The second entry retains the velocity multiplied by the square root
of the mass, including at a zero-mass limit. -/
abbrev Point (m d : ℕ) := Space m × (Fin m → Space d)

def code (A : Cloud (Fin m) d) : Point m d :=
  (A.p,fun k => Real.sqrt (A.p k) • A.z k)

variable {x : Point m d}

def cov (x : Point m d) (i j : Fin d) := ∑ k, x.2 k i * x.2 k j

def temp (x : Point m d) (i : Fin d) := cov x i i

def label (x : Point m d) (k : Fin m) : Space d :=
  (Real.sqrt (x.1 k))⁻¹ • x.2 k

structure Valid (x : Point m d) : Prop where
  nonneg : ∀ k, 0 ≤ x.1 k
  total : ∑ k, x.1 k = 1
  centered : ∀ i, ∑ k, Real.sqrt (x.1 k) * x.2 k i = 0
  diagonal : ∀ i j : Fin d, i ≠ j → cov x i j = 0
  trace : ∑ i, temp x i = (d:ℝ)

theorem label_code (A : Cloud (Fin m) d) (k : Fin m) : label (code A) k = A.z k := by
  simp only [label,code,inv_smul_smul₀ (Real.sqrt_pos.mpr (A.positive k)).ne']

theorem code_cov (A : Cloud (Fin m) d) (i j : Fin d) :
    cov (code A) i j = rawMoment A.start i j := by
  rw [rawMoment,A.integral_start,cov]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [code,Pi.smul_apply,smul_eq_mul]
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (A.positive k).le]

theorem code_temp (A : Cloud (Fin m) d) (i : Fin d) :
    temp (code A) i = diagonal A.start i := code_cov A i i

theorem code_valid (hs : Standard A.start) : Valid (code A) := by
  refine ⟨fun k => (A.positive k).le,A.total,?_,?_,?_⟩
  · intro i
    rw [← hs.centered i,firstMoment,A.integral_start]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [code,Pi.smul_apply,smul_eq_mul,← mul_assoc,Real.mul_self_sqrt (A.positive k).le]
  · intro i j hij
    rw [code_cov,hs.diagonalized i j hij]
  simp only [code_temp,hs.trace]

theorem temp_nonneg (x : Point m d) (i : Fin d) : 0 ≤ temp x i := by
  unfold temp cov
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem Valid.mass_le (h : Valid x) (k : Fin m) : x.1 k ≤ 1 := by
  rw [← h.total]
  exact Finset.single_le_sum (f := x.1) (fun i _ => h.nonneg i) (Finset.mem_univ k)

theorem Valid.temp_le (h : Valid x) (i : Fin d) : temp x i ≤ d := by
  rw [← h.trace]
  exact Finset.single_le_sum (f := temp x) (fun i _ => temp_nonneg x i) (Finset.mem_univ i)

theorem Valid.speed_le (h : Valid x) (k : Fin m) (i : Fin d) :
    |x.2 k i| ≤ Real.sqrt d := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [sq]
  exact (Finset.single_le_sum (f := fun l => x.2 l i * x.2 l i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ k)).trans (h.temp_le i)

end Peak

end
end Landau.Sharp
