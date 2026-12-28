module
public import Sharp.Poly28Scheme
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

def avg (p : Space d) := (∑ i, p i)/(d:ℝ)
def fast (d : ℕ) := 4+2/order d
def evolve (p : Space d) (T s : ℝ) (i : Fin d) :=
  avg p * Real.exp (2*(s-T)) + (p i-avg p)*Real.exp (fast d*(s-T))

theorem evolve_top (p : Space d) (T : ℝ) : evolve p T T = p := by
  funext i
  simp [evolve]

theorem evolve_pos (hd : 2 ≤ d) {p : Space d} (hp : ∀ i, 0 < p i)
    {T : ℝ} (hs : s ≤ T) (i : Fin d) : 0 < evolve p T s i := by
  have ha : 0 ≤ avg p :=
    div_nonneg (Finset.sum_nonneg (fun j _ => (hp j).le)) (by positivity)
  have hl : 2 ≤ fast d := by
    have hq := order_pos hd
    unfold fast
    linarith [show 0 < 2/order d by positivity]
  have he : Real.exp (fast d*(s-T)) ≤ Real.exp (2*(s-T)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hl (sub_nonpos.mpr hs))
  unfold evolve
  linarith only [mul_nonneg ha (sub_nonneg.mpr he),
    mul_pos (hp i) (Real.exp_pos (fast d*(s-T)))]

theorem sum_evolve (hd : 2 ≤ d) (p : Space d) (T s : ℝ) :
    (∑ i, evolve p T s i) = (d:ℝ)*avg p*Real.exp (2*(s-T)) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have he : (∑ i, p i) = (d:ℝ)*avg p := by unfold avg;field_simp
  simp only [evolve,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,he]
  ring

theorem evolve_deriv (hd : 2 ≤ d) (p : Space d) (T s : ℝ) (i : Fin d) :
    HasDerivAt (fun t => evolve p T t i)
      (4*evolve p T s i - 2*(1/order d)*others (evolve p T s) i) s := by
  have h := ((hasDerivAt_id' s).sub_const T)
  apply ((((h.const_mul 2).exp).const_mul (avg p)).add
    (((h.const_mul (fast d)).exp).const_mul (p i-avg p))).congr_deriv
  unfold others
  rw [sum_evolve hd]
  have hq := order_pos hd
  unfold evolve fast
  field_simp
  have he : (d:ℝ) = order d + 1 := by unfold order; ring
  rw [he]
  ring

theorem evolve_slope (hd : 2 ≤ d) {p : Space d} (hp : ∀ i, 0 < p i)
    {T : ℝ} (hs : s ≤ T) (i : Fin d) :
    HasDerivAt (fun t => 1/evolve p T t i) (slope (evolve p T s) i) s := by
  have hz := (evolve_pos hd hp hs i).ne'
  apply ((hasDerivAt_const s (1:ℝ)).div (evolve_deriv hd p T s i) hz).congr_deriv
  unfold slope
  have hq := order_pos hd
  field_simp
  ring

#print axioms evolve_pos
#print axioms evolve_slope

end Dual

end
end Landau.Sharp
