module
public import Sharp.Directional

@[expose] public section
namespace Landau.Sharp
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem late_exp_bound {t u : ℝ} (hu : u = Real.exp (-2*t)) (hu' : u ≤ 3/16) :
    2*t*u ≤ 8/25 := by
  have hu0 : 0 < u := hu.symm ▸ Real.exp_pos _
  by_cases ht : t ≤ 17/20
  · nlinarith only [mul_le_mul_of_nonneg_right ht hu0.le, hu']
  have hexp : 16/3 ≤ Real.exp (17/10) := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 17/1000 + 1)
      (Real.add_one_le_exp (17/1000)) 100
    rw [← Real.exp_natCast_mul,show (100:ℕ)*(17/1000:ℝ) = (17/10:ℝ) by norm_num] at h
    linarith only [h]
  have hm := mul_le_mul hexp (Real.add_one_le_exp (2*t-17/10)) (by linarith)
    (Real.exp_pos _).le
  rw [← Real.exp_add, show 17/10+(2*t-17/10)=2*t by ring] at hm
  rw [hu, neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

theorem late_covariance {t u β R B M : ℝ}
    (hU : u = Real.exp (-2*t)) (hu' : u ≤ 3/16) (hb : 0 < β)
    (hR : R = u^2 * Real.exp (-4*β*t))
    (hB : B = (u-R)/(1+2*β))
    (hM : M = u^2*Real.exp (-2*β*t)*(1-Real.exp (-2*β*t))/β) :
    1-u^2 ≤ 1-R ∧ 1-R ≤ 1 ∧ 1-R ≤ (1-u)*(1+u+2*β*u) ∧
    u*(1-u)/(1+2*β) ≤ B ∧ B ≤ u*(1-u) ∧ 0 ≤ M ∧ M ≤ (8/25)*u := by
  have hu : 0 < u := hU.symm ▸ Real.exp_pos _
  have ht : 0 ≤ t := by linarith [late_time (hU ▸ hu')]
  have hh := late_exp_bound hU hu'
  have h₁ : Real.exp (-4*β*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hb.le ht])
  have h₂ : Real.exp (-2*β*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hb.le ht])
  have hA : 1-u^2 ≤ 1-R := by
    rw [hR]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg u)]
  have hA' : 1-R ≤ (1-u)*(1+u+2*β*u) := by
    rw [hR]
    nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-4*β*t)) (sq_nonneg u),
      mul_le_mul_of_nonneg_left (by linarith : 2*t*u ≤ 1-u)
      (by positivity : 0 ≤ 2*β*u)]
  refine ⟨hA,?_,hA',?_,?_,?_,?_⟩
  · rw [hR]; exact sub_le_self _ (by positivity)
  · rw [hB]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  · rw [hB, div_le_iff₀ (by positivity)]
    linarith
  · rw [hM]
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h₂)) hb.le
  rw [hM, div_le_iff₀ hb]
  have hm : Real.exp (-2*β*t)*(1-Real.exp (-2*β*t)) ≤ 2*β*t := by
    nlinarith [Real.add_one_le_exp (-2*β*t),sq_nonneg (1-Real.exp (-2*β*t))]
  nlinarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg u),
    mul_le_mul_of_nonneg_left hh (show 0 ≤ β*u by positivity)]

#print axioms late_covariance

theorem late_chord_constants {u s β B M L A : ℝ}
    (hu : 0 < u) (hu' : u ≤ 3/16) (hs : s = 1-u)
    (hb : 0 < β) (hb' : β ≤ 1/3)
    (hA : 1-u^2 ≤ A) (hA' : A ≤ s*(1+u+2*β*u))
    (hB : u*s/(1+2*β) ≤ B) (hB' : B ≤ u*s)
    (hm : 0 ≤ M) (hm' : M ≤ (8/25)*u)
    (hl : L = (s+β*B-B+M)/((s-B)*(s+β*B))) :
    1/s ≤ L ∧ s^2*L ≤ 1-u*lateSlope β ∧ s^2/A ≥ s/(1+u+2*β*u) := by
  have hs0 : 0 < s := by linarith
  have ha : 0 < A := by nlinarith
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hq : s^2 ≤ s-B := by nlinarith only [hB',congrArg (fun z => z*s) hs]
  have hq0 : 0 < s-B := lt_of_lt_of_le (by positivity) hq
  have hp : 0 < s+β*B := by positivity
  have hl0 : 1/s ≤ L := by
    rw [hl, div_le_div_iff₀ hs0 (by positivity)]
    nlinarith only [mul_nonneg hs0.le hm,mul_nonneg hb.le (sq_nonneg B)]
  refine ⟨hl0,?_,?_⟩
  · have hM : M ≤ (128/325)*u*s := by
      nlinarith only [hm',mul_le_mul_of_nonneg_left (show 13/16 ≤ s by linarith) hu.le]
    have hL0 : 0 ≤ lateSlope β := by
      unfold lateSlope
      apply div_nonneg _ (by positivity)
      rw [sub_nonneg,le_div_iff₀ (by positivity)]
      linarith
    have hl1 : u*lateSlope β*(s+β*B) ≤ B-M := by
      have hn : s+β*B ≤ s*(1+3*β/16) := by
        nlinarith only [mul_le_mul_of_nonneg_left (hB'.trans (mul_le_mul_of_nonneg_right hu' hs0.le)) hb.le]
      apply (mul_le_mul_of_nonneg_left hn (mul_nonneg hu.le hL0)).trans
      have he : u*lateSlope β*(s*(1+3*β/16)) = u*s/(1+2*β) - (128/325)*u*s := by
        unfold lateSlope
        field_simp
      rw [he]
      linarith only [hB,hM]
    have hL : 0 ≤ L := (show 0 ≤ 1/s by positivity).trans hl0
    apply (mul_le_mul_of_nonneg_right hq hL).trans
    rw [hl, ← mul_div_assoc, div_le_iff₀ (mul_pos hq0 hp)]
    nlinarith only [mul_le_mul_of_nonneg_left hl1 hq0.le]
  rw [ge_iff_le, div_le_div_iff₀ (by positivity) ha]
  nlinarith only [mul_le_mul_of_nonneg_left hA' hs0.le]

#print axioms late_chord_constants


/-- The late-time scalar source, with the exact covariance parameters and
the directional information bounds as inputs. -/
theorem physical_source {d : ℕ} (hd : 4 ≤ d) (T I : Fin d → ℝ) {t u β R B M L : ℝ}
    (hU : u = Real.exp (-2*t)) (hu' : u ≤ 3/16) (hβ : β = 1/((d:ℝ)-1))
    (hR : R = u^2 * Real.exp (-4*β*t))
    (hB : B = (u-R)/(1+2*β))
    (hM : M = u^2*Real.exp (-2*β*t)*(1-Real.exp (-2*β*t))/β)
    (hL : L = (1-u+β*B-B+M)/((1-u-B)*(1-u+β*B)))
    (hT : ∀ i, 0 ≤ T i) (ht : ∑ i, T i = d)
    (hI : ∀ i, 1/(1-R+R*T i) ≤ I i) (hI' : ∀ i, I i ≤ L) :
    (1+β)*β*Real.exp (-4*β*t)*(1-u)^2 * (∑ i, (3*T i-5/2)*I i) <
      1+1/(d:ℝ) := by
  have hd' : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ)-1 := by linarith
  have hu : 0 < u := hU.symm ▸ Real.exp_pos _
  have hb0 : 0 < β := by rw [hβ]; positivity
  have hb' : β ≤ 1/3 := by
    rw [hβ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨ha, ha', ha'', hb, hb'', hm, hm'⟩ := late_covariance hU hu' hb0 hR hB hM
  obtain ⟨hl,hp,hn⟩ := late_chord_constants hu hu' rfl hb0 hb' ha ha'' hb hb'' hm hm' hL
  exact late_directional hd T I hU hβ hu' ha ha' hl hT ht
    (fun i => by rw [sub_sub_cancel]; exact hI i) hI' hp hn

#print axioms physical_source

end Landau.Sharp
