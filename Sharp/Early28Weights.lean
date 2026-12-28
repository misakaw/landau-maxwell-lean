module
public import Sharp.Early28Paid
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

namespace Early
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T : ℝ}

def pH (δ t : ℝ) := 1/(5*t^3+2*δ*t)
def pC (δ t : ℝ) := 1/(4*t^2+2*δ*t)
def weights (k : Fin 3) (δ t : ℝ) := axis k (pH δ t) (pC δ t)
def shift (k : Fin 3) (δ t : ℝ) := axis k (1/1000*(δ*scale t)) 0
def flat (δ t : ℝ) := fee δ (pH δ t) (pC δ t) t

variable {δ : ℝ}

theorem pH_pos (hδ : 0 ≤ δ) (ht : 0 < t) : 0 < pH δ t := by
  unfold pH
  positivity

theorem pC_pos (hδ : 0 ≤ δ) (ht : 0 < t) : 0 < pC δ t := by
  unfold pC
  positivity

theorem weight_pos (hδ : 0 ≤ δ) (ht : 0 < t) (k i : Fin 3) :
    0 < weights k δ t i :=
  axis_pos k (pH_pos hδ ht) (pC_pos hδ ht) i

theorem reciprocalH (δ t : ℝ) : 1/pH δ t-2*δ*t = 5*t^3 := by
  unfold pH
  simp

theorem reciprocalC (δ t : ℝ) : 1/pC δ t-2*δ*t = 4*t^2 := by
  unfold pC
  simp

theorem info_weight (hδ : 0 ≤ δ) (ht : 0 < t) (k i : Fin 3) :
    0 ≤ 1/weights k δ t i - 2*(δ*t) + shift k δ t i := by
  rw [← mul_assoc]
  by_cases hi : i = k
  · have ha := (scale_range ht).1
    simp only [weights,shift,axis,ite_eq_left hi,reciprocalH]
    positivity
  simp only [weights,shift,axis,ite_eq_right hi,reciprocalC]
  positivity

theorem weight_budget (hδ : 0 ≤ δ) (ht : 0 < t) :
    pH δ t*hot t t/2 + pC δ t*cold t t + flat δ t*t/2 ≤
      (1/4+237/200)*t + 21/320*(δ/t) := by
  have hh : pH δ t*(5/4*t^4+21/80*δ*t^2) ≤ t/4 := by
    rw [pH,one_div,inv_mul_le_iff₀ (by positivity)]
    linarith only [mul_nonneg hδ (sq_nonneg t)]
  have hc : pC δ t*(237/50*t^3+21/80*δ*t) ≤ 237/200*t+21/320*(δ/t) := by
    rw [pC,one_div,inv_mul_le_iff₀ (by positivity)]
    have ha : 0 ≤ 237/200*t+21/320*(δ/t) := by positivity
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show 4*t^2 ≤ 4*t^2+2*δ*t by exact le_add_of_nonneg_right (by positivity)) ha)
    exact le_of_eq (by field_simp;ring)
  rw [limit_hot,limit_cold,flat,fee]
  linarith only [hh,hc]

#print axioms info_weight
#print axioms weight_budget

end Early

end Dual

end
end Landau.Sharp
