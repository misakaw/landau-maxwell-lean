module
public import Sharp.SpectralBridge
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def envelopeP2 (x : ℝ) : ℝ := (31:ℝ)/5 - 22*x + 46*x^2 - 49*x^3
def envelopeW2 (x : ℝ) : ℝ := 11 - 40*x + 77*x^2 - 87*x^3
def envelopeP3 (x : ℝ) : ℝ := (237:ℝ)/100 - (535:ℝ)/100*x + (67:ℝ)/10*x^2 - 6*x^3
def envelopeW3 (x : ℝ) : ℝ := (464:ℝ)/100 - (116:ℝ)/10*x + (115:ℝ)/10*x^2 - 8*x^3

theorem envelopeP2_pos {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 9/50) : 0 < envelopeP2 x := by
  have hf : 0 ≤ ((9:ℝ)/50)^2 + ((9:ℝ)/50)*x + x^2 := by positivity
  have hcube : x^3 ≤ ((9:ℝ)/50)^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) hf]
  unfold envelopeP2
  nlinarith [sq_nonneg x, hcube,
    show (0:ℝ) ≤ 31/5 - 22*((9:ℝ)/50) - 49*((9:ℝ)/50)^3 by norm_num]

theorem envelopeW2_pos {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 9/50) : 0 < envelopeW2 x := by
  have hf : 0 ≤ ((9:ℝ)/50)^2 + ((9:ℝ)/50)*x + x^2 := by positivity
  have hcube : x^3 ≤ ((9:ℝ)/50)^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) hf]
  unfold envelopeW2
  nlinarith [sq_nonneg x, hcube,
    show (0:ℝ) ≤ 11 - 40*((9:ℝ)/50) - 87*((9:ℝ)/50)^3 by norm_num]

theorem envelopeP3_pos {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 13/50) : 0 < envelopeP3 x := by
  have hf : 0 ≤ ((13:ℝ)/50)^2 + ((13:ℝ)/50)*x + x^2 := by positivity
  have hcube : x^3 ≤ ((13:ℝ)/50)^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) hf]
  unfold envelopeP3
  nlinarith [sq_nonneg x, hcube,
    show (0:ℝ) ≤ 237/100 - 535/100*((13:ℝ)/50) - 6*((13:ℝ)/50)^3 by norm_num]

theorem envelopeW3_pos {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 13/50) : 0 < envelopeW3 x := by
  have hf : 0 ≤ ((13:ℝ)/50)^2 + ((13:ℝ)/50)*x + x^2 := by positivity
  have hcube : x^3 ≤ ((13:ℝ)/50)^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) hf]
  unfold envelopeW3
  nlinarith [sq_nonneg x, hcube,
    show (0:ℝ) ≤ 464/100 - 116/10*((13:ℝ)/50) - 8*((13:ℝ)/50)^3 by norm_num]

theorem sqrt_weighted_bound
    {q α U V P Q barP barQ L : ℝ}
    (hq : 0 < q) (hα0 : 0 < α) (hα1 : α < 1)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hbarP : 0 ≤ barP) (hbarQ : 0 ≤ barQ)
    (hPbar : P ≤ barP) (hQbar : Q ≤ barQ) (hL : 0 < L)
    (hbound : U*barP/α + q^2*V*barQ/(1-α) < L^2) :
    Real.sqrt (U*P) + q*Real.sqrt (V*Q) < L := by
  have hA : U*P/α ≤ U*barP/α := by
    apply div_le_div_of_nonneg_right
    · calc
        U*P = P*U := by ring
        _ ≤ barP*U := mul_le_mul hPbar le_rfl hU hbarP
        _ = U*barP := by ring
    · exact hα0.le
  have hB : q^2*V*Q/(1-α) ≤ q^2*V*barQ/(1-α) := by
    apply div_le_div_of_nonneg_right
    · calc
        q^2*V*Q = Q*(q^2*V) := by ring
        _ ≤ barQ*(q^2*V) := mul_le_mul hQbar le_rfl (mul_nonneg (sq_nonneg q) hV) hbarQ
        _ = q^2*V*barQ := by ring
    · linarith
  have hsum : U*P/α + q^2*V*Q/(1-α) < L^2 := by linarith
  let a := Real.sqrt (U*P)
  let b := q*Real.sqrt (V*Q)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := mul_nonneg hq.le (Real.sqrt_nonneg _)
  have ha2 : a^2 = U*P := by dsimp [a]; rw [Real.sq_sqrt (mul_nonneg hU hP)]
  have hb2 : b^2 = q^2*V*Q := by
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hV hQ)]
    ring
  have hden : 0 < α*(1-α) := mul_pos hα0 (by linarith)
  have hsquare : 0 ≤ (((1-α)*a-α*b)^2)/(α*(1-α)) :=
    div_nonneg (sq_nonneg _) hden.le
  have hidentity :
      U*P/α + q^2*V*Q/(1-α) - (a+b)^2 =
        (((1-α)*a-α*b)^2)/(α*(1-α)) := by
    rw [← ha2, ← hb2]
    field_simp
    ring
  have hsq : (a+b)^2 < L^2 := by linarith [hidentity, hsquare, hsum]
  have hsum_nonneg : 0 ≤ a+b := add_nonneg ha0 hb0
  have : a+b < L := by nlinarith
  simpa [a, b] using this

end
end Landau.Sharp
