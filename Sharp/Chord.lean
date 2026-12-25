module
public import Sharp.Late

@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def chordSlope (e A L : ℝ) := (3-5*e/2)*L + 5*e/(2*A)

theorem slope_floor {e u A L : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/4)
    (hu : 0 ≤ u) (hu' : u ≤ 3/16) (ha : 0 < A) (ha' : A ≤ 1)
    (hl : 1/(1-u) ≤ L) :
    3+2*u ≤ chordSlope e A L := by
  have h : 1+u ≤ 1/(1-u) := by
    rw [le_div_iff₀ (by linarith : 0 < 1-u)]
    nlinarith
  have hl' := mul_le_mul_of_nonneg_left (h.trans hl) (show 0 ≤ 3-5*e/2 by linarith)
  have h1 : 5*e/2 ≤ 5*e/(2*A) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  unfold chordSlope
  nlinarith only [h1,hl',mul_le_mul_of_nonneg_right he' hu,hu]

theorem slope_test {u A l : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 3/16)
    (ha : 1-u^2 ≤ A) (hl : 3+2*u ≤ l) :
    3*A + 5/2*(1-A) ≤ l*A^2 := by
  by_cases hc : A ≤ 1
  · have h0 : 0 ≤ 1-u^2 := by nlinarith
    have h1 := mul_le_mul hl ((sq_le_sq₀ h0 (h0.trans ha)).mpr ha) (sq_nonneg _)
      (by linarith : 0 ≤ l)
    have h2 : 3 ≤ (3+2*u)*(1-u^2)^2 := by
      have h3 : 0 ≤ 2-6*u-4*u^2 := by nlinarith
      nlinarith only [mul_nonneg hu h3, mul_nonneg (by linarith : 0 ≤ 3+2*u)
        (by positivity : 0 ≤ u^4)]
    linarith
  have h1 := mul_le_mul_of_nonneg_right hl (sq_nonneg A)
  nlinarith [mul_nonneg hu (sq_nonneg A)]

/-- The chord through the extreme temperatures dominates both signs. -/
theorem late_chord {e u A L y I : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/4)
    (hu : 0 ≤ u) (hu' : u ≤ 3/16) (ha : 1-u^2 ≤ A) (ha' : A ≤ 1)
    (hl : 1/(1-u) ≤ L) (hy : 0 ≤ y) (hy' : e*y ≤ 1)
    (hI : 1/(A+(1-A)*y) ≤ I) (hI' : I ≤ L) :
    (3*y-5/2)*I ≤ chordSlope e A L * y - 5/(2*A) := by
  have ha0 : 0 < A := by nlinarith
  have hsl := slope_floor he he' hu hu' ha0 ha' hl
  have hs := slope_test hu hu' ha hsl
  have hp : 0 ≤ 1-A := sub_nonneg.mpr ha'
  rcases le_total 0 (3*y-5/2) with h|h
  · apply (mul_le_mul_of_nonneg_left hI' h).trans
    have hla : 1/A ≤ L :=
      (one_div_le_one_div_of_le (by linarith : 0 < 1-u) (by nlinarith : 1-u ≤ A)).trans hl
    have hmain := mul_nonneg (sub_nonneg.mpr hy') (sub_nonneg.mpr hla)
    unfold chordSlope
    rw [show 5*e/(2*A) = (5/2)*e*(1/A) by ring, show 5/(2*A) = (5/2)*(1/A) by ring]
    linarith only [hmain]
  apply (mul_le_mul_of_nonpos_left hI h).trans
  have hpos : 0 ≤ chordSlope e A L := by linarith
  have hp' : 0 < A+(1-A)*y := by positivity
  have h1 := mul_le_mul_of_nonneg_right hs hy
  have h2 := mul_nonneg (mul_nonneg (mul_nonneg hpos ha0.le) hp) (sq_nonneg y)
  field_simp
  linarith only [h1,h2]

#print axioms late_chord
end
end Landau.Sharp
