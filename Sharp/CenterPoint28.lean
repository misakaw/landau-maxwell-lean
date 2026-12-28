module
public import Sharp.ThinElliptic28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Center

open Landau.Dynamics Landau.Velocity.Atom


variable [NeZero d]

def theta (d : ℕ) [NeZero d] (b : ℝ) (i : Fin d) :=
  b + if i = 0 then (d:ℝ)*(1-b) else 0

/-- The visible measure is a single point at zero. Each of the other d
rows retains one diagonal entry of the covariance in the limit. -/
def point (d : ℕ) [NeZero d] (b : ℝ) : Peak.Point (d+1) d :=
  (Fin.cases 1 (fun _ => 0),Fin.cases 0 (fun i => Real.sqrt (theta d b i) • e i))

theorem theta_nonneg (hb : b ∈ Icc (0:ℝ) 1) (i : Fin d) :
    0 ≤ theta d b i := by
  have hp := hb.1
  have hq := sub_nonneg.mpr hb.2
  unfold theta
  split <;> positivity

theorem covariance (hb : b ∈ Icc (0:ℝ) 1) (i j : Fin d) :
    Peak.cov (point d b) i j = if i = j then theta d b i else 0 := by
  rw [Peak.cov,Fin.sum_univ_succ]
  simp only [point,Fin.cases_zero,Fin.cases_succ,Pi.zero_apply,zero_mul,zero_add,
    Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst j
      simp [e,Real.mul_self_sqrt (theta_nonneg hb i)]
    simp [e,h]
  · intro k _ hk
    simp [e,hk]
  simp

theorem temp (hb : b ∈ Icc (0:ℝ) 1) (i : Fin d) :
    Peak.temp (point d b) i = theta d b i := by
  rw [Peak.temp,covariance hb,ite_eq_left rfl]

theorem valid (hb : b ∈ Icc (0:ℝ) 1) : Peak.Valid (point d b) := by
  constructor
  · intro k
    cases k using Fin.cases <;> simp [point]
  · simp [Fin.sum_univ_succ,point]
  · intro i
    simp [Fin.sum_univ_succ,point]
  · intro i j hij
    rw [covariance hb,ite_eq_right hij]
  simp only [temp hb,theta,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  simp
  ring

theorem hot (hd : 2 ≤ d) (hb : b ∈ Icc (0:ℝ) 1) :
    Thin.delta (point d b) 0 = b := by
  rw [Thin.delta,temp hb,theta,ite_eq_left rfl,div_eq_iff (order_pos hd).ne']
  unfold order
  ring

theorem lower (hd : 2 ≤ d) (hb : b ∈ Icc (0:ℝ) 1) (i : Fin d) :
    b ≤ Thin.delta (point d b) i := by
  by_cases hi : i = 0
  · rw [hi,hot hd hb]
  rw [Thin.delta,temp hb,theta,ite_eq_right hi,le_div_iff₀ (order_pos hd),order]
  nlinarith only [mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg (α := ℝ) d)]

theorem central (d : ℕ) [NeZero d] (b t : ℝ) :
    Peak.lawAt (point d b) t = Peak.branch (point d b) t 0 := by
  rw [Peak.lawAt,Fin.sum_univ_succ]
  simp [point]

theorem zero (d : ℕ) [NeZero d] (b : ℝ) :
    Peak.label (point d b) 0 = 0 := by simp [Peak.label,point]

#print axioms valid
#print axioms lower
#print axioms central

end Center

end
end Landau.Sharp
