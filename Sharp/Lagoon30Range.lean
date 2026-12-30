module
public import Sharp.Lagoon30Terms
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Lagoon
variable {d : ℕ}

variable {j t : ℝ} {E F : ℝ → ℝ}

namespace System
variable (h : System j E F) (hj : j ∈ Icc (0:ℝ) (1/3)) (ht : t ∈ Ioc (0:ℝ) (103/1000))

include h hj ht

theorem forceE : |weight j t * deriv E t + E t| ≤ 1/24*t^3 := by
  have ht0 := ht.1
  rw [h.eqE t ht,abs_mul,abs_of_pos (by positivity : 0<t^3)]
  exact mul_le_mul_of_nonneg_right (first_bound hj) (by positivity)

theorem valueE : |E t| ≤ 1/80*t^4 := by
  have hsub : ∀ s ∈ Ioc (0:ℝ) t, s ∈ Ioc (0:ℝ) (103/1000) :=
    fun _ hs => ⟨hs.1,hs.2.trans ht.2⟩
  refine envelope (B:=weight j) (n:=3) ht.1.le (by norm_num) (show (0:ℝ)<1 by positivity)
    h.initE (fun s hs => (h.diffE s ⟨hs.1,hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
    (fun s hs => h.diffE s (Ioc_subset_Icc_self (hsub s hs)))
    (fun s hs => le_trans (by norm_num) (base hj (hsub s hs))) ?_
  intro s hs
  have hs0 := hs.1
  rw [one_mul]
  refine (h.forceE hj (hsub s hs)).trans ?_
  norm_num
  linarith only [mul_le_mul_of_nonneg_right (base hj (hsub s hs))
    (show 0 ≤ s^3 by positivity),show 0 ≤ s^3 by positivity]

theorem forceF : |weight j t * deriv F t + 2*(1+j)*F t| ≤ 13/120*t^4 := by
  have he := h.valueE hj ht
  rw [h.eqF t ht]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (by positivity : 0 ≤ t^4)]
  linarith only [he,mul_le_mul_of_nonneg_right (second_bound hj)
    (show 0 ≤ t^4 by positivity)]

theorem valueF : |F t| ≤ 1/40*t^5 := by
  have hj0 := hj.1
  have hsub : ∀ s ∈ Ioc (0:ℝ) t, s ∈ Ioc (0:ℝ) (103/1000) :=
    fun _ hs => ⟨hs.1,hs.2.trans ht.2⟩
  refine envelope (B:=weight j) (n:=4) ht.1.le (by norm_num) (show (0:ℝ)<2*(1+j) by positivity)
    h.initF (fun s hs => (h.diffF s ⟨hs.1,hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
    (fun s hs => h.diffF s (Ioc_subset_Icc_self (hsub s hs)))
    (fun s hs => le_trans (by norm_num) (base hj (hsub s hs))) ?_
  intro s hs
  refine (h.forceF hj (hsub s hs)).trans ?_
  norm_num
  linarith only [mul_le_mul_of_nonneg_right (base hj (hsub s hs))
    (show 0 ≤ s^4 by positivity),show 0 ≤ s^4 by positivity]

#print axioms valueE
#print axioms valueF

end System

end Lagoon
end
end Landau.Sharp
