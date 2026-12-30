module
public import Sharp.Rill29Path
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity
noncomputable section
set_option autoImplicit false

namespace Basin

def zCoeff (j : ℝ) : ℕ → ℝ
  | 0 => 1
  | h+1 => (((h:ℝ)+1)*(1-j)-1)/((h:ℝ)+2) * zCoeff j h

def cCoeff (j : ℝ) : ℕ → ℝ
  | 0 => 1
  | h+1 =>
      (2*zCoeff j (h+1) + (((h:ℝ)+2)*(1-j)-2*(1+j))*cCoeff j h) /
        ((h:ℝ)+3)

def zTaylor4 (j t : ℝ) := ∑ h ∈ Finset.range 5, zCoeff j h * t^h
def cTaylor4 (j t : ℝ) := ∑ h ∈ Finset.range 5, cCoeff j h * t^h

theorem zCoeff_abs_le (j : ℝ) (hj0 : 0 ≤ j) (hj1 : j ≤ 1/3) :
    ∀ h : ℕ, 1 ≤ h → |zCoeff j h| ≤ 1/6 := by
  intro h hh
  induction h with
  | zero => omega
  | succ n ih =>
      by_cases hn : n = 0
      · subst n
        simp [zCoeff]
        rw [abs_le]
        constructor <;> nlinarith
      · have hn1 : 1 ≤ n := by omega
        have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn1
        have ha : 0 ≤ (((n:ℝ)+1)*(1-j)-1)/((n:ℝ)+2) := by
          apply div_nonneg
          · nlinarith [hj1, hnR]
          · positivity
        have hm : (((n:ℝ)+1)*(1-j)-1)/((n:ℝ)+2) ≤ 1 := by
          apply (div_le_one (by positivity : (0:ℝ)<(n:ℝ)+2)).2
          nlinarith [hj0, hnR]
        rw [zCoeff]
        calc
          |(((n:ℝ)+1)*(1-j)-1)/((n:ℝ)+2) * zCoeff j n| =
              |(((n:ℝ)+1)*(1-j)-1)/((n:ℝ)+2)| * |zCoeff j n| := abs_mul _ _
          _ ≤ 1 * |zCoeff j n| := by rw [abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
          _ ≤ 1 * (1/6) := by nlinarith [ih hn1]
          _ = 1/6 := by norm_num

theorem cCoeff_abs_le (j : ℝ) (hj0 : 0 ≤ j) (hj1 : j ≤ 1/3) :
    ∀ h : ℕ, |cCoeff j h| ≤ 1 := by
  intro h
  induction h with
  | zero => simp [cCoeff]
  | succ n ih =>
      by_cases hn0 : n = 0
      · subst n
        simp [cCoeff, zCoeff]
        rw [abs_le]
        constructor <;> nlinarith [hj0, hj1]
      · by_cases hn1 : n = 1
        · subst n
          simp [cCoeff, zCoeff]
          rw [abs_le]
          constructor <;> nlinarith [hj0, hj1, sq_nonneg j]
        · have hn2 : 2 ≤ n := by omega
          have hz : |zCoeff j (n+1)| ≤ 1/6 := zCoeff_abs_le j hj0 hj1 (n+1) (by omega)
          have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn2
          have hM : |(n:ℝ) - ((n:ℝ)+4)*j| ≤ (n:ℝ) := by
            rw [abs_le]
            constructor
            · have hprod : ((n:ℝ)+4)*j ≤ ((n:ℝ)+4)/3 :=
                (mul_le_mul_of_nonneg_left hj1 (by positivity)).trans_eq (by ring)
              nlinarith [hnR, hprod]
            · have hprod : 0 ≤ ((n:ℝ)+4)*j := mul_nonneg (by positivity) hj0
              nlinarith [hprod]
          have hc : |cCoeff j n| ≤ 1 := ih
          rw [cCoeff]
          have heqM : ((n:ℝ)+2)*(1-j)-2*(1+j) = (n:ℝ)-((n:ℝ)+4)*j := by ring_nf
          have hM' : |((n:ℝ)+2)*(1-j)-2*(1+j)| ≤ (n:ℝ) := by
            rw [heqM]
            exact hM
          have hden : 0 < (n:ℝ)+3 := by positivity
          rw [abs_div]
          rw [abs_of_pos hden]
          apply (div_le_one hden).2
          have hterm : |((n:ℝ)+2)*(1-j)-2*(1+j)| * |cCoeff j n| ≤ (n:ℝ) := by
            calc
              |((n:ℝ)+2)*(1-j)-2*(1+j)| * |cCoeff j n|
                  ≤ |((n:ℝ)+2)*(1-j)-2*(1+j)| * 1 :=
                    mul_le_mul_of_nonneg_left hc (abs_nonneg _)
              _ ≤ (n:ℝ) := by simpa using hM'
          have hsum : |2*zCoeff j (n+1) +
                (((n:ℝ)+2)*(1-j)-2*(1+j))*cCoeff j n| ≤
              2 * (|zCoeff j (n+1)|) +
                (|((n:ℝ)+2)*(1-j)-2*(1+j)|) * (|cCoeff j n|) := by
            calc
              _ ≤ |2*zCoeff j (n+1)| +
                    |(((n:ℝ)+2)*(1-j)-2*(1+j))*cCoeff j n| := abs_add_le _ _
              _ = 2 * (|zCoeff j (n+1)|) +
                    (|((n:ℝ)+2)*(1-j)-2*(1+j)|) * (|cCoeff j n|) := by
                      rw [abs_mul, abs_mul]
                      norm_num
          have hz2 : 2*|zCoeff j (n+1)| ≤ 2*(1/6) := by nlinarith [hz]
          nlinarith [hsum, hz2, hterm]

end Basin
end
end Landau.Sharp
