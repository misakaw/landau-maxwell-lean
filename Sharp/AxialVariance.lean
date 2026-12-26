module
public import Sharp.AxialPolynomials
@[expose] public section
namespace Landau.Sharp.Axial
open Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem variance2_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < cap 1 ((r x)^8) x ∧ 0 < 1-(r x)^8 ∧ 0 < s x ∧
      0 < low 1 ((r x)^8) x ∧ 0 < high 1 ((r x)^8) x := by
  have hr : 0 < r x ∧ r x < 1 := by
    unfold r
    constructor <;> linarith
  have hu : 0 < u x ∧ u x < 1 := by
    unfold u
    constructor
    · exact pow_pos hr.1 2
    · nlinarith [hr.2]
  have hR : 0 < (u x)^4 ∧ (u x)^4 < 1 := by
    constructor
    · exact pow_pos hu.1 4
    · exact pow_lt_one₀ hu.1.le hu.2 (by norm_num)
  have hR_eq : (r x)^8 = (u x)^4 := by unfold u; ring
  have hcap : cap 1 ((r x)^8) x = (1-(u x)^2)^2 := by
    rw [hR_eq]
    unfold cap
    ring
  have hlow : low 1 ((r x)^8) x = (1-u x)^2*((u x)^2+2*u x+3)/3 := by
    rw [hR_eq]
    unfold low s drift n
    ring
  have hhigh : high 1 ((r x)^8) x = 1-u x + (u x-(u x)^4)/3 := by
    rw [hR_eq]
    unfold high s drift n
    ring
  have hs : 0 < s x := by
    unfold s
    linarith [hu.2]
  have hcappos : 0 < cap 1 ((r x)^8) x := by
    rw [hcap]
    have h : 0 < 1-(u x)^2 := by nlinarith [hu.1, hu.2]
    exact sq_pos_of_pos h
  have hlowpos : 0 < low 1 ((r x)^8) x := by
    rw [hlow]
    have h1u : 0 < 1-u x := by linarith [hu.2]
    have hfactor : 0 < (u x)^2+2*u x+3 := by nlinarith [hu.1]
    exact div_pos (mul_pos (sq_pos_of_pos h1u) hfactor) (by norm_num)
  have hhighpos : 0 < high 1 ((r x)^8) x := by
    rw [hhigh]
    have hpow : (u x)^4 < u x := by
      have h3 : (u x)^3 < 1 := pow_lt_one₀ hu.1.le hu.2 (by norm_num)
      nlinarith [mul_pos hu.1 (sub_pos.mpr h3)]
    linarith [hs, hpow]
  exact ⟨hcappos, by linarith [hR.2], hs, hlowpos, hhighpos⟩

theorem variance3_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < cap 2 ((r x)^6) x ∧ 0 < 1-(r x)^6 ∧ 0 < s x ∧
      0 < low 2 ((r x)^6) x ∧ 0 < high 2 ((r x)^6) x := by
  have hr : 0 < r x ∧ r x < 1 := by
    unfold r
    constructor <;> linarith
  have hu : 0 < u x ∧ u x < 1 := by
    unfold u
    constructor
    · exact pow_pos hr.1 2
    · nlinarith [hr.2]
  have hR : 0 < (u x)^3 ∧ (u x)^3 < 1 := by
    constructor
    · exact pow_pos hu.1 3
    · exact pow_lt_one₀ hu.1.le hu.2 (by norm_num)
  have hR_eq : (r x)^6 = (u x)^3 := by unfold u; ring
  have hcap : cap 2 ((r x)^6) x = (1-u x)^2*(1+2*u x) := by
    rw [hR_eq]
    unfold cap
    ring
  have hlow : low 2 ((r x)^6) x = (1-u x)^2*(u x+2)/2 := by
    rw [hR_eq]
    unfold low s drift n
    ring
  have hhigh : high 2 ((r x)^6) x = 1-u x + (u x-(u x)^3)/4 := by
    rw [hR_eq]
    unfold high s drift n
    ring
  have hs : 0 < s x := by
    unfold s
    linarith [hu.2]
  have hcappos : 0 < cap 2 ((r x)^6) x := by
    rw [hcap]
    have hfactor : 0 < 1+2*u x := by nlinarith [hu.1]
    have h1u : 0 < 1-u x := by linarith [hu.2]
    exact mul_pos (sq_pos_of_pos h1u) hfactor
  have hlowpos : 0 < low 2 ((r x)^6) x := by
    rw [hlow]
    have hfactor : 0 < u x+2 := by linarith [hu.1]
    have h1u : 0 < 1-u x := by linarith [hu.2]
    exact div_pos (mul_pos (sq_pos_of_pos h1u) hfactor) (by norm_num)
  have hhighpos : 0 < high 2 ((r x)^6) x := by
    rw [hhigh]
    have hpow : (u x)^3 < u x := by
      have h2 : (u x)^2 < 1 := by nlinarith [hu.1, hu.2]
      nlinarith [mul_pos hu.1 (sub_pos.mpr h2)]
    linarith [hs, hpow]
  exact ⟨hcappos, by linarith [hR.2], hs, hlowpos, hhighpos⟩

end
end Landau.Sharp.Axial
