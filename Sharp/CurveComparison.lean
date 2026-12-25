module
public import Sharp.Excursion
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem curve_compare {t C b a : ℝ} (ht : 0 < t) (y g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume 0 t)
    (hbal : ∀ x ∈ Icc 0 t, y x - y 0 = ∫ r in (0:ℝ)..x, g r)
    (hstat : ∀ᵐ x : ℝ, x ∈ Icc 0 t → 0 < x →
      C - b * scale x + a * scale x ^ 2 < (Real.exp (2*x)-1)*y x →
      2*(Real.exp (2*x)-1)*y x + (Real.exp (2*x)-1)^2 * (y x + g x/2) ≤
        C-2*b*scale x+3*a*scale x^2) :
    (Real.exp (2*t)-1)*y t ≤ C - b * scale t + a * scale t^2 := by
  let f : ℝ → ℝ := fun x => Real.exp (-2*x) * (b-a*scale x)
  let fd : ℝ → ℝ := fun x => -2*Real.exp (-2*x)*(b+a*(2*Real.exp (-2*x)-1))
  let Y : ℝ → ℝ := fun x => y x + f x
  let G : ℝ → ℝ := fun x => g x + fd x
  have hfderiv (x : ℝ) : HasDerivAt f (fd x) x := by
    have he := ((hasDerivAt_id' x).const_mul (-2)).exp
    have hs : HasDerivAt scale (2*Real.exp (-2*x)) x := by
      unfold scale
      convert (he.const_sub 1) using 1
      ring_nf
    have h := he.mul ((hasDerivAt_const x b).sub (hs.const_mul a))
    convert h using 1
    dsimp [f, fd, scale]
    ring_nf
  have hfcont : Continuous f := by
    dsimp [f]
    unfold scale
    fun_prop
  have hfdcont : Continuous fd := by
    dsimp [fd]
    fun_prop
  have hfi : IntervalIntegrable fd volume 0 t :=
    hfdcont.continuousOn.intervalIntegrable_of_Icc ht.le
  have hGi : IntervalIntegrable G volume 0 t := by
    dsimp [G]
    exact hg.add hfi
  have hbal' : ∀ x ∈ Icc 0 t, Y x - Y 0 = ∫ r in (0:ℝ)..x, G r := by
    intro x hx
    have hxle : 0 ≤ x := hx.1
    have hgx : IntervalIntegrable g volume 0 x := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hxle]
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.le] at hg
      exact hg.mono_set (Icc_subset_Icc_right hx.2)
    have hfix : IntervalIntegrable fd volume 0 x :=
      hfdcont.continuousOn.intervalIntegrable_of_Icc hxle
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxle
      hfcont.continuousOn (fun r _ => hfderiv r) hfix
    have hadd := intervalIntegral.integral_add hgx hfix
    calc
      Y x - Y 0 = (y x-y 0) + (f x-f 0) := by dsimp [Y]; ring
      _ = (∫ r in (0:ℝ)..x, g r) + (∫ r in (0:ℝ)..x, fd r) := by
        rw [hbal x hx, hFTC]
      _ = ∫ r in (0:ℝ)..x, G r := by
        dsimp [G]
        exact hadd.symm
  have hstat' : ∀ᵐ x : ℝ, x ∈ Icc 0 t →
      0 < scaledGap C Y x →
      2*(Real.exp (2*x)-1)*Y x + (Real.exp (2*x)-1)^2 * (Y x + G x/2) ≤ C := by
    filter_upwards [hstat] with x hx
    intro hxI hZ
    have hxpos : 0 < x := by
      by_contra hn
      have hx0 : x = 0 := by linarith [hxI.1]
      subst x
      simp [scaledGap, scale] at hZ
    have hscale : 0 < scale x := (scale_range hxpos).1
    have he : (Real.exp (2*x)-1)*Real.exp (-2*x) = scale x := by
      have hu : Real.exp (2*x)*Real.exp (-2*x) = 1 := by
        rw [← Real.exp_add]
        norm_num
      unfold scale
      nlinarith [hu]
    have htrig : C-b*scale x+a*scale x^2 < (Real.exp (2*x)-1)*y x := by
      have hZ' : 0 < scale x * ((Real.exp (2*x)-1)*Y x-C) := by
        simpa [scaledGap] using hZ
      have hbase : C < (Real.exp (2*x)-1)*Y x := by
        have hpos : 0 < (Real.exp (2*x)-1)*Y x-C :=
          (mul_pos_iff_of_pos_left hscale).mp hZ'
        linarith
      have hcorr : (Real.exp (2*x)-1) *
          (Real.exp (-2*x) * (b-a*scale x)) = b*scale x-a*scale x^2 := by
        rw [← mul_assoc, he]
        ring
      dsimp [Y, f] at hbase
      rw [mul_add] at hbase
      rw [hcorr] at hbase
      nlinarith
    have hbase := hx hxI hxpos htrig
    have hs : scale x = 1-Real.exp (-2*x) := rfl
    have hid : 2*(Real.exp (2*x)-1)*Y x + (Real.exp (2*x)-1)^2 *
        (Y x + G x/2) =
        2*(Real.exp (2*x)-1)*y x + (Real.exp (2*x)-1)^2 *
          (y x + g x/2) + 2*b*scale x-3*a*scale x^2 := by
      have hc1 : (Real.exp (2*x)-1)*f x = b*scale x-a*scale x^2 := by
        dsimp [f]
        rw [← mul_assoc, he]
        ring
      have hc2 : f x + fd x/2 = -a*(Real.exp (-2*x))^2 := by
        dsimp [f, fd]
        rw [hs]
        ring
      have hc3 : (Real.exp (2*x)-1)^2*(f x+fd x/2) = -a*scale x^2 := by
        rw [hc2]
        have ht : (Real.exp (2*x)-1)^2 * (Real.exp (-2*x))^2 = scale x^2 := by
          calc
            _ = ((Real.exp (2*x)-1)*Real.exp (-2*x))^2 := by ring
            _ = scale x^2 := by rw [he]
        calc
          _ = -a*((Real.exp (2*x)-1)^2*(Real.exp (-2*x))^2) := by ring
          _ = -a*scale x^2 := by rw [ht]
      calc
        _ = 2*(Real.exp (2*x)-1)*y x + (Real.exp (2*x)-1)^2*(y x+g x/2) +
            2*((Real.exp (2*x)-1)*f x) + (Real.exp (2*x)-1)^2*(f x+fd x/2) := by
              dsimp [Y, G]
              ring
        _ = _ := by rw [hc1, hc3]; ring
    rw [hid]
    linarith
  have hstart : scaledGap C Y 0 ≤ 0 := by simp [scaledGap, scale]
  have hfinish := positive_scaled (a := 0) (b := t) (C := C) (y := Y) (g := G)
    (by linarith) hGi hbal' hstart hstat'
  have hscale : 0 < scale t := (scale_range ht).1
  have hraw : scale t * ((Real.exp (2*t)-1)*Y t-C) ≤ 0 := by
    simpa [scaledGap] using hfinish
  have hinner : (Real.exp (2*t)-1)*Y t-C ≤ 0 :=
    nonpos_of_mul_nonpos_right hraw hscale
  have he : (Real.exp (2*t)-1)*Real.exp (-2*t) = scale t := by
    have hu : Real.exp (2*t)*Real.exp (-2*t) = 1 := by
      rw [← Real.exp_add]
      norm_num
    unfold scale
    nlinarith [hu]
  dsimp [Y, f] at hinner
  have hcorr : (Real.exp (2*t)-1) *
      (Real.exp (-2*t) * (b-a*scale t)) = b*scale t-a*scale t^2 := by
    rw [← mul_assoc, he]
    ring
  rw [mul_add, hcorr] at hinner
  linarith

#print axioms curve_compare
end
end Landau.Sharp
