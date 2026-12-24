module

public import Landau.PlaneCertificate
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Landau.Plane.Moments

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

open Landau.Plane

/-! A polynomial matrix certificate for the three expected `A` Gram blocks. -/

def enhancedF (a : ℝ) : Sym4 :=
  ⟨5441 + 3240*a - 2160*a^2 + 360*a^3,
   -503 + 1183*a - 1053*a^2 + 414*a^3 - 72*a^4,
   -778 + 936*a - 378*a^2 + 189*a^3,
   -6264 - 253*a + 342*a^2 - 846*a^3 + 171*a^4,
   26480 - 26264*a + 7493*a^2 - 828*a^3,
   -575 + 1048*a - 1242*a^2 + 738*a^3,
   -24813 + 20329*a - 305*a^2 - 2277*a^3 + 216*a^4,
   3416 - 5346*a + 2475*a^2,
   -558 + 3572*a - 4905*a^2 + 2916*a^3 - 963*a^4,
   32913 - 25812*a + 5996*a^2 - 450*a^3 + 1053*a^4⟩

def enhancedMinor1 (a : ℝ) : ℝ := (enhancedF a).g11

def enhancedMinor2 (a : ℝ) : ℝ :=
  (enhancedF a).g11 * (enhancedF a).g22 - (enhancedF a).g12^2

def enhancedMinor3 (a : ℝ) : ℝ :=
  let F := enhancedF a
  F.g11 * F.g22 * F.g33 + 2*F.g12*F.g13*F.g23 - F.g11*F.g23^2 -
    F.g22*F.g13^2 - F.g33*F.g12^2

def enhancedMinor4 (a : ℝ) : ℝ :=
  let F := enhancedF a
  let m11 := F.g22*(F.g33*F.g44-F.g34^2) - F.g23*(F.g23*F.g44-F.g24*F.g34) +
    F.g24*(F.g23*F.g34-F.g24*F.g33)
  let m12 := F.g12*(F.g33*F.g44-F.g34^2) - F.g23*(F.g13*F.g44-F.g14*F.g34) +
    F.g24*(F.g13*F.g34-F.g14*F.g33)
  let m13 := F.g12*(F.g23*F.g44-F.g24*F.g34) - F.g22*(F.g13*F.g44-F.g14*F.g34) +
    F.g24*(F.g13*F.g24-F.g14*F.g23)
  let m14 := F.g12*(F.g23*F.g34-F.g24*F.g33) - F.g22*(F.g13*F.g34-F.g14*F.g33) +
    F.g23*(F.g13*F.g24-F.g14*F.g23)
  F.g11*m11 - F.g12*m12 + F.g13*m13 - F.g14*m14

def bernstein {n : ℕ} (c : Fin (n+1) → ℝ) (a : ℝ) : ℝ :=
  ∑ i : Fin (n+1), c i * a^(i.1) * (1-a)^(n-i.1)

def jensenWeights1 : Fin 5 → ℝ := ![5441, 25004, 40206, 27524, 6881]
def jensenWeights2 : Fin 9 → ℝ :=
  ![143824671, 1094680242, 3531689352, 6344975700, 6965136315,
    4790476602, 2015601822, 473472000, 47347200]
def jensenWeights3 : Fin 13 → ℝ :=
  ![473028191091, 4778808137730, 21549716117433, 57545103051324,
    101622328738128, 125382062898126, 111216954700989, 71818910765568,
    33748415810127, 11362192833276, 2630025583488, 379182394368,
    25790939136]
def jensenWeights4 : Fin 17 → ℝ :=
  ![256655460087, 1064005258194072, 9133720430980509,
    35140623897797370, 80211325301305398, 121246882001187372,
    128345303175833430, 98183894832349938, 55279564561175391,
    23123428344477900, 7191973744334775, 1641413075956830,
    263542239253458, 26671624330158, 1237733431488, 0, 0]

theorem enhancedMinor1_eq_bernstein (a : ℝ) :
    enhancedMinor1 a = bernstein jensenWeights1 a := by
  unfold enhancedMinor1 enhancedF bernstein jensenWeights1
  simp [Fin.sum_univ_succ]
  ring

theorem enhancedMinor2_eq_bernstein (a : ℝ) :
    enhancedMinor2 a = bernstein jensenWeights2 a := by
  unfold enhancedMinor2 enhancedF bernstein jensenWeights2
  simp [Fin.sum_univ_succ]
  ring

theorem enhancedMinor3_eq_bernstein (a : ℝ) :
    enhancedMinor3 a = bernstein jensenWeights3 a := by
  unfold enhancedMinor3 enhancedF bernstein jensenWeights3
  simp [Fin.sum_univ_succ]
  ring

theorem enhancedMinor4_eq_bernstein (a : ℝ) :
    enhancedMinor4 a = bernstein jensenWeights4 a := by
  unfold enhancedMinor4 enhancedF bernstein jensenWeights4
  simp [Fin.sum_univ_succ]
  ring

theorem bernstein_nonneg {n : ℕ} (c : Fin (n+1) → ℝ) (a : ℝ)
    (hc : ∀ i, 0 ≤ c i) (ha : 0 ≤ a) (ha' : a ≤ 1) : 0 ≤ bernstein c a := by
  unfold bernstein
  apply Finset.sum_nonneg
  intro i hi
  have h₁ : 0 ≤ a^(i.1) := pow_nonneg ha _
  have h₂ : 0 ≤ (1-a)^(n-i.1) := pow_nonneg (by linarith) _
  exact mul_nonneg (mul_nonneg (hc i) h₁) h₂

theorem bernstein_pos {n : ℕ} (c : Fin (n+1) → ℝ) (a : ℝ)
    (hc : ∀ i, 0 < c i) (ha : 0 ≤ a) (ha' : a ≤ 1) : 0 < bernstein c a := by
  unfold bernstein
  apply Finset.sum_pos'
  · intro i hi
    have h₁ : 0 ≤ a^(i.1) := pow_nonneg ha _
    have h₂ : 0 ≤ (1-a)^(n-i.1) := pow_nonneg (by linarith) _
    exact mul_nonneg (mul_nonneg (hc i).le h₁) h₂
  · by_cases h1 : a = 1
    · subst a
      refine ⟨Fin.last n, by simp, ?_⟩
      simp
      exact hc (Fin.last n)
    · have ha_lt : a < 1 := by
        by_contra hn
        have h1a : 1 ≤ a := le_of_not_gt hn
        exact h1 (le_antisymm ha' h1a)
      have hsub : 0 < 1-a := sub_pos.mpr ha_lt
      refine ⟨0, by simp, ?_⟩
      simp
      exact mul_pos (hc 0) (by positivity)

theorem jensenWeights1_pos (i : Fin 5) : 0 < jensenWeights1 i := by
  fin_cases i <;> norm_num [jensenWeights1]

theorem jensenWeights2_pos (i : Fin 9) : 0 < jensenWeights2 i := by
  fin_cases i <;> norm_num [jensenWeights2]

theorem jensenWeights3_pos (i : Fin 13) : 0 < jensenWeights3 i := by
  fin_cases i <;> norm_num [jensenWeights3]

theorem jensenWeights4_nonneg (i : Fin 17) : 0 ≤ jensenWeights4 i := by
  fin_cases i <;> norm_num [jensenWeights4]

theorem jensenWeights4_pos (i : Fin 15) : 0 < jensenWeights4 (Fin.castLT i (by omega)) := by
  fin_cases i <;> norm_num [jensenWeights4]

theorem enhancedMinor1_pos {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    0 < enhancedMinor1 a := by
  rw [enhancedMinor1_eq_bernstein]
  exact bernstein_pos jensenWeights1 a jensenWeights1_pos ha ha'

theorem enhancedMinor2_pos {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    0 < enhancedMinor2 a := by
  rw [enhancedMinor2_eq_bernstein]
  exact bernstein_pos jensenWeights2 a jensenWeights2_pos ha ha'

theorem enhancedMinor3_pos {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    0 < enhancedMinor3 a := by
  rw [enhancedMinor3_eq_bernstein]
  exact bernstein_pos jensenWeights3 a jensenWeights3_pos ha ha'

theorem enhancedMinor4_nonneg {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    0 ≤ enhancedMinor4 a := by
  rw [enhancedMinor4_eq_bernstein]
  exact bernstein_nonneg jensenWeights4 a jensenWeights4_nonneg ha ha'

theorem enhancedF_psd {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (enhancedF a).PSD := by
  have h1 : 0 < (enhancedF a).g11 := enhancedMinor1_pos ha ha'
  have h2 : 0 < enhancedMinor2 a := enhancedMinor2_pos ha ha'
  have h3 : 0 < enhancedMinor3 a := enhancedMinor3_pos ha ha'
  have h4 : 0 ≤ enhancedMinor4 a := enhancedMinor4_nonneg ha ha'
  let F := enhancedF a
  let D2 := enhancedMinor2 a
  let D3 := enhancedMinor3 a
  let D4 := enhancedMinor4 a
  let u := F.g11*F.g23 - F.g12*F.g13
  let v := F.g11*F.g24 - F.g12*F.g14
  let t := F.g11*D2*F.g34 - F.g13*F.g14*D2 - u*v
  have hG : F.g11 ≠ 0 := by dsimp [F]; exact ne_of_gt h1
  have hD2 : D2 ≠ 0 := ne_of_gt (show 0 < D2 by exact h2)
  have hD3 : D3 ≠ 0 := ne_of_gt (show 0 < D3 by exact h3)
  have hgd : F.g11 * D3 ≠ 0 := mul_ne_zero (ne_of_gt h1) hD3
  intro x1 x2 x3 x4
  have hsquares : F.quad x1 x2 x3 x4 =
      F.g11 * (x1 + (F.g12*x2 + F.g13*x3 + F.g14*x4)/F.g11)^2 +
      (D2/F.g11) * (x2 + (u*x3+v*x4)/D2)^2 +
      (D3/D2) * (x3 + (t*x4)/(F.g11*D3))^2 +
      (D4/D3) * x4^2 := by
    dsimp [Sym4.quad]
    field_simp [hG, hD2, hD3, hgd]
    simp only [D2, D3, D4, u, v, t, enhancedMinor2, enhancedMinor3,
      enhancedMinor4]
    ring
  change 0 ≤ F.quad x1 x2 x3 x4
  rw [hsquares]
  positivity

end
end Landau.Plane.Moments
