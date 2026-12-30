module
public import Sharp.Basin29Coefficients
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace Basin

def base (j t : ℝ) := 1-(1-j)*t
def u (j t : ℝ) := (base j t) ^ (1/(1-j))
def zRaw (j t : ℝ) := (1-u j t)/t
def z (j t : ℝ) := if t = 0 then 1 else zRaw j t
def dRaw (j t : ℝ) := u j t*(1-Real.rpow (u j t) (1+2*j))/(1+2*j)
def cRaw (j t : ℝ) := (1-u j t-dRaw j t)/((1+j)*t^2)
def c0 (j t : ℝ) := if t = 0 then 1 else cRaw j t

theorem base_pos {j t : ℝ} (hj0 : 0 ≤ j) (hj1 : j ≤ 1/3)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 103/1000) : 0 < base j t := by
  unfold base
  have hb : 0 ≤ 1-j := by linarith
  have htlo : 1-(1-j)*t ≥ 1-t := by nlinarith
  linarith

theorem u_hasDerivAt {j t : ℝ} (hj0 : 0 ≤ j) (hj1 : j ≤ 1/3)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 103/1000) :
    HasDerivAt (u j) (-((base j t)^(j/(1-j)))) t := by
  have hb := base_pos hj0 hj1 ht0 ht1
  have hden : 1-j ≠ 0 := by linarith
  have hbase : HasDerivAt (base j) (-(1-j)) t := by
    simpa only [base, mul_one] using! ((hasDerivAt_id' t).const_mul (1-j)).const_sub 1
  have hr := (Real.hasDerivAt_rpow_const (x:=base j t) (p:=1/(1-j)) (Or.inl hb.ne')).comp t hbase
  have hexp : 1/(1-j)-1 = j/(1-j) := by field_simp; ring
  rw [hexp] at hr
  have hder : (1/(1-j)) * (base j t ^ (j/(1-j))) * (-(1-j)) =
      -base j t ^ (j/(1-j)) := by field_simp [hden]
  rw [hder] at hr
  change HasDerivAt (fun s => base j s ^ (1/(1-j))) _ t at hr
  exact hr

theorem z_deriv {j t : ℝ} (hj0 : 0 ≤ j) (hj1 : j ≤ 1/3)
    (ht0 : 0 < t) (ht1 : t ≤ 103/1000) :
    HasDerivAt (z j) (((base j t)^(j/(1-j)) - z j t)/t) t := by
  have hb := base_pos hj0 hj1 (le_of_lt ht0) ht1
  have hu := u_hasDerivAt hj0 hj1 (le_of_lt ht0) ht1
  have hnum : HasDerivAt (fun s => 1-u j s) ((base j t)^(j/(1-j))) t := by
    have hsub := (hasDerivAt_const t (1:ℝ)).sub hu
    have hfun : (fun s : ℝ => 1-u j s) = (fun _ : ℝ => (1:ℝ)) - u j := by
      funext s
      rfl
    rw [hfun]
    simpa using hsub
  have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
  have hraw0 := hnum.div hid ht0.ne'
  have hraw : HasDerivAt (zRaw j)
      ((base j t)^(j/(1-j))/t - (1-u j t)/t^2) t := by
    change HasDerivAt (fun s => (1-u j s)/s) _ t at hraw0
    change HasDerivAt (fun s => (1-u j s)/s) _ t
    convert hraw0 using 1
    field_simp
  have hevent : (fun s => z j s) =ᶠ[𝓝 t] (zRaw j) := by
    filter_upwards [eventually_ne_nhds ht0.ne'] with s hs
    simp [z, zRaw, hs]
  have hz := hraw.congr_of_eventuallyEq hevent
  have hzt : z j t = zRaw j t := by simp [z, ne_of_gt ht0]
  have hder : (base j t)^(j/(1-j))/t - (1-u j t)/t^2 =
      ((base j t)^(j/(1-j))-z j t)/t := by
    rw [hzt]
    unfold zRaw
    field_simp
  rw [hder] at hz
  exact hz

end Basin
end
end Landau.Sharp
