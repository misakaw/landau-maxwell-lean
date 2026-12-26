module
public import Sharp.AxialPolynomials
@[expose] public section
namespace Landau.Sharp.Axial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000

private def gap3_poly (y : ℝ) := (611489649199300749/9765625000000000) + y*((9156824739412857/19531250000000) + y*((1266474114388809/781250000000) + y*((6699319169679/1953125000) + y*((768159123729/156250000) + y*((38777493591/7812500) + y*((222060421/62500) + y*((1105758/625) + y*((29141/50) + y*((114) + y*((10) + y*(0)))))))))))

private theorem gap3_lower {y : ℝ} (hy : 0 ≤ y) (hb : y ≤ 13/50) :
    0 < gap3_poly y := by
  have h0 : (0:ℝ) ≤ 0 := le_rfl
  have h1 := horner_bound hy hb h0 (10) (10) (by norm_num) (by norm_num)
  have h2 := horner_bound hy hb h1 (114) (114) (by norm_num) (by norm_num)
  have h3 := horner_bound hy hb h2 (29141/50) (29141/50) (by norm_num) (by norm_num)
  have h4 := horner_bound hy hb h3 (1105758/625) (442303/250) (by norm_num) (by norm_num)
  have h5 := horner_bound hy hb h4 (222060421/62500) (1776483/500) (by norm_num) (by norm_num)
  have h6 := horner_bound hy hb h5 (38777493591/7812500) (4963519/1000) (by norm_num) (by norm_num)
  have h7 := horner_bound hy hb h6 (768159123729/156250000) (2458109/500) (by norm_num) (by norm_num)
  have h8 := horner_bound hy hb h7 (6699319169679/1953125000) (3430051/1000) (by norm_num) (by norm_num)
  have h9 := horner_bound hy hb h8 (1266474114388809/781250000000) (810543/500) (by norm_num) (by norm_num)
  have h10 := horner_bound hy hb h9 (9156824739412857/19531250000000) (468829/1000) (by norm_num) (by norm_num)
  have h11 := horner_bound hy hb h10 (611489649199300749/9765625000000000) (7827/125) (by norm_num) (by norm_num)
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 7827/125) h11

private theorem gap3_identity (x : ℝ) : gap 2 (r x ^ 6) x =
    x^5 * gap3_poly (13/50-x) := by
  generalize he : (13/50:ℝ)-x = y
  have he' : x = 13/50-y := by linarith
  rw [he']
  simp only [gap3_poly, gap, cap, an, dn, n, r, u, s]
  ring

theorem gap3_pos {x : ℝ} (hx : 0 < x) (hb : x ≤ 13/50) : 0 < gap 2 (r x ^ 6) x := by
  rw [gap3_identity]
  exact mul_pos (pow_pos hx _) (gap3_lower (sub_nonneg.mpr hb) (sub_le_self _ hx.le))

end
end Landau.Sharp.Axial
