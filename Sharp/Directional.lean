module
public import Sharp.Chord

@[expose] public section
namespace Landau.Sharp
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- From the individual directional bounds to the rank-one source.
Here A = 1 - R, e = 1/d, and L is the upper chord at temperature d. -/
theorem chord_sum {d : ℕ} (hd : 4 ≤ d) (T I : Fin d → ℝ) {u A L : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 3/16) (ha : 1-u^2 ≤ A) (ha' : A ≤ 1)
    (hl : 1/(1-u) ≤ L) (hT : ∀ i, 0 ≤ T i) (ht : ∑ i, T i = d)
    (hI : ∀ i, 1/(A+(1-A)*T i) ≤ I i) (hI' : ∀ i, I i ≤ L) :
    (∑ i, (3*T i-5/2)*I i) ≤
      (3*(d:ℝ)-5/2)*L - ((d:ℝ)-1)*5/(2*A) := by
  have hd' : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  have ha0 : 0 < A := by nlinarith
  have he : 1/(d:ℝ) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hd'
  have hmax (i : Fin d) : 1/(d:ℝ) * T i ≤ 1 := by
    have h := Finset.single_le_sum (f := T) (fun j _ => hT j) (Finset.mem_univ i)
    rw [ht] at h
    field_simp
    exact h
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    late_chord (by positivity) he hu hu' ha ha' hl (hT i) (hmax i) (hI i) (hI' i))).trans
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ht, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold chordSlope
  apply le_of_eq
  field_simp
  ring

theorem late_directional {d : ℕ} (hd : 4 ≤ d) (T I : Fin d → ℝ) {t u A L β : ℝ}
    (he : u = Real.exp (-2*t)) (hb : β = 1/((d:ℝ)-1))
    (hu' : u ≤ 3/16) (ha : 1-u^2 ≤ A) (ha' : A ≤ 1)
    (hl : 1/(1-u) ≤ L) (hT : ∀ i, 0 ≤ T i) (ht : ∑ i, T i = d)
    (hI : ∀ i, 1/(A+(1-A)*T i) ≤ I i) (hI' : ∀ i, I i ≤ L)
    (hplus : (1-u)^2*L ≤ 1-u*lateSlope β)
    (hminus : (1-u)^2/A ≥ (1-u)/(1+u+2*β*u)) :
    (1+β)*β*Real.exp (-4*β*t)*(1-u)^2 * (∑ i, (3*T i-5/2)*I i) <
      1+1/(d:ℝ) := by
  have hd' : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ)-1 := by linarith
  have hu : 0 < u := he.symm ▸ Real.exp_pos _
  have hb0 : 0 < β := by rw [hb]; positivity
  have hb' : β ≤ 1/3 := by
    rw [hb]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hq : β*((d:ℝ)-1) = 1 := by rw [hb]; field_simp
  have hquot : β / (1+β) = 1/(d:ℝ) := by
    have hp : 0 < (d:ℝ) := by linarith
    field_simp
    linarith
  have hend := late_physical hb0.le hb' (show Real.exp (-2*t) ≤ 3/16 by rwa [← he])
  rw [← he,hquot] at hend
  have hsum := chord_sum hd T I hu.le hu' ha ha' hl hT ht hI hI'
  have hmain : β*(1-u)^2 * (∑ i, (3*T i-5/2)*I i) ≤ lateBracket β u := by
    apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ β*(1-u)^2)).trans
    have he' : β*(1-u)^2*((3*(d:ℝ)-5/2)*L-((d:ℝ)-1)*5/(2*A)) =
        (3+β/2)*((1-u)^2*L) - 5/2*((1-u)^2/A) := by
      rw [show β*(1-u)^2*((3*(d:ℝ)-5/2)*L-((d:ℝ)-1)*5/(2*A)) =
        (3*(β*((d:ℝ)-1))+β/2)*((1-u)^2*L) -
          (β*((d:ℝ)-1))*5/2*((1-u)^2/A) by ring, hq]
      ring
    rw [he']
    unfold lateBracket
    rw [show 5*(1-u)/(2*(1+u+2*β*u)) = 5/2*((1-u)/(1+u+2*β*u)) by field_simp]
    linarith only [mul_le_mul_of_nonneg_left hplus (by positivity : 0 ≤ 3+β/2),hminus]
  apply lt_of_le_of_lt _ hend
  convert mul_le_mul_of_nonneg_left hmain (show 0 ≤ (1+β)*Real.exp (-4*β*t) by positivity) using 1
  ring

#print axioms late_directional
end Landau.Sharp
