module
public import Sharp.Pack29Box
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Axial.Box
open Set
variable {p : Box} {a : ℝ}

namespace Good
theorem s_pos (hp : p.Good) : 0 < p.s := mul_pos hp.x.1 hp.y.1
theorem s_le (hp : p.Good) : p.s ≤ 1/3 :=
  (mul_le_of_le_one_left hp.y.1.le hp.x.2).trans hp.y.2
theorem u_pos (hp : p.Good) : 0 < p.u := by unfold u; linarith only [hp.s_le]
theorem U_pos (hp : p.Good) : 0 < p.U := by unfold U; linarith only [hp.y.2]
theorem P_pos (hp : p.Good) : 0 < p.P := by unfold P; linarith only [hp.s_le]
theorem n_pos (hp : p.Good) : 0 < p.n := add_pos one_pos hp.j.1
theorem L_pos (hp : p.Good) : 0 < p.L :=
  mul_pos (mul_pos (by norm_num) hp.u_pos) hp.U_pos
theorem M_pos (hp : p.Good) : 0 < p.M := add_pos one_pos (mul_pos hp.j.1 hp.R)
theorem B_range (hp : p.Good) : p.B ∈ Icc (0:ℝ) 2 := by
  have hj := hp.j.1
  have hs := hp.s_pos
  have hw : 0 < p.w := by linarith only [hp.w.1]
  unfold B n
  constructor
  · positivity
  have hj' := mul_le_mul hp.j.2 hp.j.2 hj.le (by norm_num)
  have he := mul_le_mul hp.s_le hp.w.2 hw.le (by norm_num)
  linarith only [hj',he,hp.j.2]

theorem K_pos (hp : p.Good) : 0 < p.K := by
  unfold K n
  linarith only [hp.j.1,mul_le_mul hp.s_le hp.B_range.2 hp.B_range.1 (by norm_num)]

theorem K_le (hp : p.Good) : p.K ≤ 8/3 := by
  unfold K n
  linarith only [hp.j.2,mul_nonneg hp.s_pos.le hp.B_range.1]

theorem D_pos (hp : p.Good) : 0 < p.D := by
  have h : 0 < p.P-p.s*p.K := by
    unfold P
    linarith only [hp.s_le,mul_le_mul hp.s_le hp.K_le hp.K_pos.le (by norm_num)]
  exact add_pos hp.P_pos (mul_pos hp.j.1 h)

theorem l_pos (hp : p.Good) (ha : 0 ≤ a) : 0 < p.l a :=
  add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by norm_num) hp.U_pos) hp.u_pos)
    (mul_nonneg hp.j.1.le ha)

theorem r_pos (hp : p.Good) (ha : a ≤ p.H) : 0 < p.r a := by
  have hh : p.H ≤ 1-p.x := mul_le_of_le_one_right (sub_nonneg.mpr hp.x.2)
    (sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) hp.y.1.le) hp.U_pos.le))
  unfold r u s
  linarith only [mul_le_mul_of_nonneg_left (ha.trans hh) hp.y.1.le,hp.y.2]

#print axioms D_pos
end Good
end Axial.Box

end
end Landau.Sharp.Digits.Vector
