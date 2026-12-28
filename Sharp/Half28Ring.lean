module
public import Sharp.Slide28Branch
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Half

theorem ring_bound {x δ u g : ℝ} (hx : 0 < x) (hd : 0 < δ) (hu : 0 ≤ u)
    (he : 3/4*((1/(24*x)+2)*u)+(1/12+4*x)*(δ/x)/4 < g)
    (hg : (2*g)^2 ≤ u/x) :
    δ^2*(1+48*x)^2/(576*x) < u ∧ u < 256*x/(1+48*x)^2 := by
  let A : ℝ := 3/4*((1/(24*x)+2)*u)
  let B : ℝ := (1/12+4*x)*(δ/x)/4
  have hAform : A = u*(1+48*x)/(32*x) := by
    dsimp [A]
    field_simp [ne_of_gt hx]
    ; ring
  have hBform : B = δ*(1+48*x)/(48*x) := by
    dsimp [B]
    field_simp [ne_of_gt hx]
    ; ring
  have hA_nonneg : 0 ≤ A := by rw [hAform]; positivity
  have hB_pos : 0 < B := by rw [hBform]; positivity
  have he' : A + B < g := by simpa [A, B] using he
  have hg_pos : 0 < g := by linarith
  have hA_lt : A < g := by linarith
  have hB_lt : B < g := by linarith
  have hAsq : 4*A^2 < u/x := by
    have hsq : A^2 < g^2 := by
      have hp : 0 < (g-A)*(g+A) :=
        mul_pos (sub_pos.mpr hA_lt) (by linarith)
      nlinarith [hp]
    nlinarith [hsq, hg]
  have hBsq : 4*B^2 < u/x := by
    have hsq : B^2 < g^2 := by
      have hp : 0 < (g-B)*(g+B) :=
        mul_pos (sub_pos.mpr hB_lt) (by linarith)
      nlinarith [hp]
    nlinarith [hsq, hg]
  have hAeq : 4*A^2 = u^2*(1+48*x)^2/(256*x^2) := by
    rw [hAform]
    field_simp [ne_of_gt hx]
    ; ring
  have hBeq : 4*B^2 = δ^2*(1+48*x)^2/(576*x^2) := by
    rw [hBform]
    field_simp [ne_of_gt hx]
    ; ring
  have hscaleA : u^2*(1+48*x)^2 < 256*u*x := by
    calc
      u^2*(1+48*x)^2 = (4*A^2)*(256*x^2) := by
        rw [hAeq]
        field_simp [ne_of_gt hx]
      _ < (u/x)*(256*x^2) := mul_lt_mul_of_pos_right hAsq (by positivity)
      _ = 256*u*x := by field_simp [ne_of_gt hx]
  have hu_pos : 0 < u := by
    by_contra hnot
    have hu0 : u = 0 := le_antisymm (by
      by_contra h
      exact hnot (lt_of_not_ge h)) hu
    subst u
    have hz := hAsq
    simp [A] at hz
  have hscaleB : δ^2*(1+48*x)^2 < 576*u*x := by
    calc
      δ^2*(1+48*x)^2 = (4*B^2)*(576*x^2) := by
        rw [hBeq]
        field_simp [ne_of_gt hx]
      _ < (u/x)*(576*x^2) := mul_lt_mul_of_pos_right hBsq (by positivity)
      _ = 576*u*x := by field_simp [ne_of_gt hx]
  constructor
  · apply (div_lt_iff₀ (by positivity : 0 < 576*x)).2
    nlinarith [hscaleB]
  · apply (lt_div_iff₀ (sq_pos_of_pos (by positivity : 0 < 1+48*x))).2
    have htarget : u*(1+48*x)^2 < 256*x := by
      by_contra hnot
      have hmul : 0 ≤ u*(u*(1+48*x)^2-256*x) :=
        mul_nonneg hu_pos.le (sub_nonneg.mpr (le_of_not_gt hnot))
      nlinarith [hscaleA, hmul]
    exact htarget

#print axioms ring_bound

end Half
end
end Landau.Sharp
