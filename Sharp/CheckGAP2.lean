module
public import Sharp.AxialPolynomials
@[expose] public section
namespace Landau.Sharp.Axial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000

private def gap2_poly (y : ℝ) := (16638084726128426153317361/122070312500000000000000) + y*((1458176157235473696476547/1220703125000000000000) + y*((249962022178758886148971/48828125000000000000) + y*((3469578069969830522431/244140625000000000) + y*((554536877715615271401/19531250000000000) + y*((8377041738368823661/195312500000000) + y*((392347643079273563/7812500000000) + y*((900099506187849/19531250000) + y*((103709081518123/3125000000) + y*((581614478701/31250000) + y*((9978683961/1250000) + y*((15835711/6250) + y*((280571/500) + y*((387/5) + y*((5) + y*(0)))))))))))))))

private theorem gap2_lower {y : ℝ} (hy : 0 ≤ y) (hb : y ≤ 9/50) :
    0 < gap2_poly y := by
  have h0 : (0:ℝ) ≤ 0 := le_rfl
  have h1 := horner_bound hy hb h0 (5) (5) (by norm_num) (by norm_num)
  have h2 := horner_bound hy hb h1 (387/5) (387/5) (by norm_num) (by norm_num)
  have h3 := horner_bound hy hb h2 (280571/500) (280571/500) (by norm_num) (by norm_num)
  have h4 := horner_bound hy hb h3 (15835711/6250) (2533713/1000) (by norm_num) (by norm_num)
  have h5 := horner_bound hy hb h4 (9978683961/1250000) (7982947/1000) (by norm_num) (by norm_num)
  have h6 := horner_bound hy hb h5 (581614478701/31250000) (18611663/1000) (by norm_num) (by norm_num)
  have h7 := horner_bound hy hb h6 (103709081518123/3125000000) (16593453/500) (by norm_num) (by norm_num)
  have h8 := horner_bound hy hb h7 (900099506187849/19531250000) (23042547/500) (by norm_num) (by norm_num)
  have h9 := horner_bound hy hb h8 (392347643079273563/7812500000000) (25110249/500) (by norm_num) (by norm_num)
  have h10 := horner_bound hy hb h9 (8377041738368823661/195312500000000) (42890453/1000) (by norm_num) (by norm_num)
  have h11 := horner_bound hy hb h10 (554536877715615271401/19531250000000000) (3549036/125) (by norm_num) (by norm_num)
  have h12 := horner_bound hy hb h11 (3469578069969830522431/244140625000000000) (14211391/1000) (by norm_num) (by norm_num)
  have h13 := horner_bound hy hb h12 (249962022178758886148971/48828125000000000000) (2559611/500) (by norm_num) (by norm_num)
  have h14 := horner_bound hy hb h13 (1458176157235473696476547/1220703125000000000000) (1194537/1000) (by norm_num) (by norm_num)
  have h15 := horner_bound hy hb h14 (16638084726128426153317361/122070312500000000000000) (136299/1000) (by norm_num) (by norm_num)
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 136299/1000) h15

private theorem gap2_identity (x : ℝ) : gap 1 (r x ^ 8) x =
    x^5 * gap2_poly (9/50-x) := by
  generalize he : (9/50:ℝ)-x = y
  have he' : x = 9/50-y := by linarith
  rw [he']
  simp only [gap2_poly, gap, cap, an, dn, n, r, u, s]
  ring

theorem gap2_pos {x : ℝ} (hx : 0 < x) (hb : x ≤ 9/50) : 0 < gap 1 (r x ^ 8) x := by
  rw [gap2_identity]
  exact mul_pos (pow_pos hx _) (gap2_lower (sub_nonneg.mpr hb) (sub_le_self _ hx.le))

end
end Landau.Sharp.Axial
