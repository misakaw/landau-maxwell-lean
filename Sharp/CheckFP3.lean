module
public import Sharp.AxialPolynomials
@[expose] public section
namespace Landau.Sharp.Axial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000

private def fp3_poly (y : ℝ) := (2844460204473057863463602719821/953674316406250000000000000000) + y*((198627464440802320951667762061/4768371582031250000000000000) + y*((50524220600123861723174776377/381469726562500000000000000) + y*((743390778713870179021887981/3814697265625000000000000) + y*((-6501998641750128328691709/15258789062500000000000) + y*((-2706644085710730860068623/1525878906250000000000) + y*((98178817216259705080383/30517578125000000000) + y*((19203150497598397889469/610351562500000000) + y*((140218316066082894513/1525878906250000) + y*((7871911380822935001/48828125000000) + y*((237374585353291579/1220703125000) + y*((16518371484678079/97656250000) + y*((209906683882537/1953125000) + y*((1926076232587/39062500) + y*((2451571109/156250) + y*((49084951/15625) + y*((181043/625) + y*((-332/25) + y*((-4) + y*(0)))))))))))))))))))

private theorem fp3_lower {y : ℝ} (hy : 0 ≤ y) (hb : y ≤ 13/50) :
    0 < fp3_poly y := by
  have h0 : (0:ℝ) ≤ 0 := le_rfl
  have h1 := horner_bound hy hb h0 (-4) (-4) (by norm_num) (by norm_num)
  have h2 := horner_bound hy hb h1 (-332/25) (-358/25) (by norm_num) (by norm_num)
  have h3 := horner_bound hy hb h2 (181043/625) (57189/200) (by norm_num) (by norm_num)
  have h4 := horner_bound hy hb h3 (49084951/15625) (785359/250) (by norm_num) (by norm_num)
  have h5 := horner_bound hy hb h4 (2451571109/156250) (3138011/200) (by norm_num) (by norm_num)
  have h6 := horner_bound hy hb h5 (1926076232587/39062500) (49307551/1000) (by norm_num) (by norm_num)
  have h7 := horner_bound hy hb h6 (209906683882537/1953125000) (53736111/500) (by norm_num) (by norm_num)
  have h8 := horner_bound hy hb h7 (16518371484678079/97656250000) (42287031/250) (by norm_num) (by norm_num)
  have h9 := horner_bound hy hb h8 (237374585353291579/1220703125000) (9722863/50) (by norm_num) (by norm_num)
  have h10 := horner_bound hy hb h9 (7871911380822935001/48828125000000) (32243349/200) (by norm_num) (by norm_num)
  have h11 := horner_bound hy hb h10 (140218316066082894513/1525878906250000) (3675739/40) (by norm_num) (by norm_num)
  have h12 := horner_bound hy hb h11 (19203150497598397889469/610351562500000000) (31462441/1000) (by norm_num) (by norm_num)
  have h13 := horner_bound hy hb h12 (98178817216259705080383/30517578125000000000) (3217123/1000) (by norm_num) (by norm_num)
  have h14 := horner_bound hy hb h13 (-2706644085710730860068623/1525878906250000000000) (-1773827/1000) (by norm_num) (by norm_num)
  have h15 := horner_bound hy hb h14 (-6501998641750128328691709/15258789062500000000000) (-887311/1000) (by norm_num) (by norm_num)
  have h16 := horner_bound hy hb h15 (743390778713870179021887981/3814697265625000000000000) (-17913/500) (by norm_num) (by norm_num)
  have h17 := horner_bound hy hb h16 (50524220600123861723174776377/381469726562500000000000000) (123131/1000) (by norm_num) (by norm_num)
  have h18 := horner_bound hy hb h17 (198627464440802320951667762061/4768371582031250000000000000) (8331/200) (by norm_num) (by norm_num)
  have h19 := horner_bound hy hb h18 (2844460204473057863463602719821/953674316406250000000000000000) (1491/500) (by norm_num) (by norm_num)
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1491/500) h19

private theorem fp3_identity (x : ℝ) : fp 2 (r x ^ 6) x (P3 x) (Q3 x) (dP3 x) =
    x^8 * fp3_poly (13/50-x) := by
  generalize he : (13/50:ℝ)-x = y
  have he' : x = 13/50-y := by linarith
  rw [he']
  simp only [fp3_poly, fp, cap, an, dn, n, r, u, P3, Q3, envelopeP3, envelopeW3, dP3]
  ring

theorem fp3_pos {x : ℝ} (hx : 0 < x) (hb : x ≤ 13/50) : 0 < fp 2 (r x ^ 6) x (P3 x) (Q3 x) (dP3 x) := by
  rw [fp3_identity]
  exact mul_pos (pow_pos hx _) (fp3_lower (sub_nonneg.mpr hb) (sub_le_self _ hx.le))

end
end Landau.Sharp.Axial
