module
public import Sharp.Slide28Window
public import Sharp.ShiftMain28
public import Sharp.ShiftVelocity28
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

namespace Prompt.Slide
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

open Landau.Velocity.Walk
variable {ι : Type} [Fintype ι] {C : Cloud ι 3}

/-- Coefficient of the squared transverse label, in unscaled velocity. -/
def factor (t : ℝ) := 1/(24*Axial.timeX t)+2
def allowanceAt (t : ℝ) (k : Fin 3) (v : Space 3) := factor t*r2 (Shift.off k v)
def valueAt (ρ : Measure (Space 3)) (t : ℝ) (k : Fin 3) (v : Space 3) :=
  deriv (Shift.dilation ρ k t v) 1

theorem average (hn : Standard C.start) (ht : 0 < t) (k : Fin 3) :
    ∑ i, C.p i * allowanceAt t k (C.z i) = threshold t (diffusivity C.start k) := by
  unfold allowanceAt
  simp only [mul_left_comm (C.p _) (factor t),← Finset.mul_sum]
  rw [Shift.cloud_side Early.h3 C hn k,Early.q3]
  have hx := Axial.timeX_pos ht
  unfold factor threshold limit
  field_simp
  ring

theorem branch_sum (hn : Standard C.start) (ht : 0 < t) (hb : t ≤ 1/2) (k : Fin 3) :
    deriv (Shift.cloudEnergy C k t) 1 = ∑ i, C.p i * valueAt C.start t k (C.z i) := by
  have h (i : ι) := Shift.dilation_diff (s := (1:ℝ)) Early.h3 hn ht hb k (C.z i)
    (show (0:ℝ) ≤ 1 by norm_num)
  have hc := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (h i).hasDerivAt.const_mul (C.p i))
  exact hc.deriv

theorem from_branches (hn : Standard C.start) (ht : 0 < t) (hb : t ≤ 1/2)
    (h : ∀ i, valueAt C.start t k (C.z i) ≤ allowanceAt t k (C.z i)) :
    deriv (Shift.cloudEnergy C k t) 1 ≤ threshold t (diffusivity C.start k) := by
  rw [branch_sum hn ht hb,← average hn ht]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (C.positive i).le

theorem from_rays (hn : Standard C.start) (ht : 0 < t)
    (h : Shift.Rays C.start k t (1/24+2*t)) :
    deriv (Shift.cloudEnergy C k t) 1 ≤ threshold t (diffusivity C.start k) := by
  have hh := (h.cloud_bound (A:=C) Early.h3 hn ht (zero_le_one : (0:ℝ) ≤ 1)).2
  rw [Early.q3] at hh
  refine hh.trans (le_trans (le_of_eq ?_) (linear_threshold ht (hn.diffusivity_nonneg Early.h3 k)))
  field_simp
  ring

#print axioms from_branches
#print axioms from_rays

end Prompt.Slide

end Dual

end
end Landau.Sharp
