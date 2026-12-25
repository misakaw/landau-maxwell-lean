module
public import Sharp.Propagation

@[expose] public section
namespace Landau.Sharp
open Set
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

def majorant (x : ℝ) := (19 / 486 : ℝ) * (x + 36*x^2 - 16*x^3 + 4*x^4)
def integrand (x : ℝ) := (19 / 486 : ℝ) * (1 + 72*x - 48*x^2 + 16*x^3)

theorem majorant_deriv (x : ℝ) : HasDerivAt majorant (integrand x) x := by
  have h := hasDerivAt_id' x
  have hd := (((h.add ((h.pow 2).const_mul 36)).sub
    ((h.pow 3).const_mul 16)).add ((h.pow 4).const_mul 4)).const_mul (19/486:ℝ)
  unfold majorant integrand
  convert hd using 1
  norm_num
  ring

theorem source_le {x : ℝ} (hx : 0 ≤ x) :
    19/6 * x / (1+x) ≤ integrand x := by
  rw [div_le_iff₀ (by positivity)]
  unfold integrand
  nlinarith only [sq_nonneg ((1 - 2*x)^2)]

theorem majorant_le {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    majorant x ≤ 475/486 * x := by
  have h : 0 ≤ 4*x^2-12*x+24 := by nlinarith [sq_nonneg (2*x-3)]
  unfold majorant
  nlinarith only [mul_nonneg (mul_nonneg hx (sub_nonneg.mpr h1)) h]

/-- In the early range z=ns/δ≤1, G(z)=z W(δz/n).
Use a cubic upper bound with a fourth-power remainder. -/
theorem early_cap (G G' : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1)
    (hc : ContinuousOn G (Icc 0 t)) (hd : ∀ x ∈ Ioo 0 t, HasDerivAt G (G' x) x)
    (hi : G 0 ≤ 0) (hs : ∀ x ∈ Ioo 0 t, G' x ≤ 19/6 * x / (1+x)) :
    G t / t ≤ 475/486 ∧ G t / t < 1 := by
  have hm : Continuous majorant := continuous_iff_continuousAt.mpr fun x =>
    (majorant_deriv x).continuousAt
  obtain ⟨x, hx, h⟩ := exists_hasDerivAt_eq_slope
    (fun x => G x - majorant x) (fun x => G' x - integrand x) ht
    (hc.sub hm.continuousOn) (fun x hx => (hd x hx).sub (majorant_deriv x))
  have hh : G' x - integrand x ≤ 0 := sub_nonpos.mpr ((hs x hx).trans (source_le hx.1.le))
  rw [h, div_le_iff₀ (sub_pos.mpr ht)] at hh
  have h0 : majorant 0 = 0 := by norm_num [majorant]
  have hb : G t / t ≤ 475/486 := by
    rw [div_le_iff₀ ht]
    linarith only [h0, hi, hh, majorant_le ht.le h1]
  exact ⟨hb,hb.trans_lt (by norm_num)⟩

#print axioms early_cap
end
end Landau.Sharp
