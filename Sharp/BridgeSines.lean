module
public import Sharp.BridgeScales
public import Sharp.GreenIntegral
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def sineWave (n : ℕ) (t : ℝ) := Real.sqrt 2 * Real.sin ((((n:ℝ)+1)*Real.pi)*t)

private theorem int_cos_freq (a : ℝ) (ha : a ≠ 0) :
    (∫ t in (0:ℝ)..1, Real.cos (a*t)) = Real.sin a / a := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun x : ℝ => Real.sin (a*x)/a) (Real.cos (a*t)) t := by
    intro t ht
    have h := ((Real.hasDerivAt_sin (a*t)).comp t
      (hasDerivAt_const_mul (x := t) a)).div_const a
    convert h using 1 <;> simp [mul_comm]; field_simp [ha]
  have hcont : Continuous (fun x : ℝ => Real.cos (a*x)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)]
  simp

private theorem int_cos_integer_pi (p : ℤ) (hp : p ≠ 0) :
    (∫ t in (0:ℝ)..1, Real.cos (((p:ℝ)*Real.pi)*t)) = 0 := by
  rw [int_cos_freq _ (mul_ne_zero (Int.cast_ne_zero.mpr hp) Real.pi_ne_zero)]
  rw [Real.sin_int_mul_pi]
  simp

theorem sine_affine (n : ℕ) (z w : ℝ) :
    (∫ t in (0:ℝ)..1, sineWave n t * (z+t*w)) =
      (Real.sqrt 2 / (((n:ℝ)+1)*Real.pi)) * (if Odd (n+1) then 2*z+w else -w) := by
  let a : ℝ := ((n:ℝ)+1)*Real.pi
  have ha : a ≠ 0 := by dsimp [a]; positivity
  have ha' : a = ((n:ℝ)+1)*Real.pi := rfl
  have hk : a = ((n+1:ℕ):ℝ)*Real.pi := by dsimp [a]; push_cast; ring
  have hs : Real.sin a = 0 := by rw [hk, Real.sin_nat_mul_pi]
  have hc : Real.cos a = (-1:ℝ)^(n+1) := by rw [hk, Real.cos_nat_mul_pi]
  simp only [sineWave]
  simp only [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  have hchange : (∫ t in (0:ℝ)..1, Real.sin (((n:ℝ)+1)*(Real.pi*t)) * (z+t*w)) =
      ∫ t in (0:ℝ)..1, Real.sin (a*t) * (z+t*w) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have hfreq : ((n:ℝ)+1)*(Real.pi*t) = a*t := by dsimp [a]; ring
    change Real.sin (((n:ℝ)+1)*(Real.pi*t)) * (z+t*w) = Real.sin (a*t) * (z+t*w)
    rw [hfreq]
  rw [hchange, affine_sin_integral ha]
  simp only [sineAntideriv, mul_one, Real.sin_zero, Real.cos_zero, zero_mul, mul_zero, add_zero]
  rw [hs, hc]
  have heven : Even (n+1) ∨ Odd (n+1) := Nat.even_or_odd _
  rcases heven with he | ho
  · have hp : (-1:ℝ)^(n+1) = 1 := by simpa using he.neg_one_pow
    have hno : ¬ Odd (n+1) := Nat.not_odd_iff_even.mpr he
    simp [hno, hp]
    rw [← ha']
    field_simp [ha]
    ring
  · have hp : (-1:ℝ)^(n+1) = -1 := by simpa using ho.neg_one_pow
    simp [ho, hp]
    rw [← ha']
    field_simp [ha]
    ring

theorem sine_orthogonal (n m : ℕ) :
    (∫ t in (0:ℝ)..1, sineWave n t * sineWave m t) = if n=m then 1 else 0 := by
  let j : ℤ := (n:ℤ)+1
  let k : ℤ := (m:ℤ)+1
  let a : ℝ := (j:ℝ)*Real.pi
  let b : ℝ := (k:ℝ)*Real.pi
  have ha : a = (((n:ℝ)+1)*Real.pi) := by dsimp [a,j]; push_cast; ring
  have hb : b = (((m:ℝ)+1)*Real.pi) := by dsimp [b,k]; push_cast; ring
  have hpoint : ∀ t : ℝ,
      sineWave n t * sineWave m t =
        Real.cos ((a-b)*t) - Real.cos ((a+b)*t) := by
    intro t
    simp only [sineWave]
    rw [← ha, ← hb]
    rw [show (a-b)*t = a*t-b*t by ring, show (a+b)*t = a*t+b*t by ring,
      Real.cos_sub, Real.cos_add]
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    calc
      Real.sqrt 2 * Real.sin (a*t) * (Real.sqrt 2 * Real.sin (b*t)) =
          (Real.sqrt 2 * Real.sqrt 2) *
            (Real.sin (a*t) * Real.sin (b*t)) := by ring
      _ = 2 * (Real.sin (a*t) * Real.sin (b*t)) := by rw [hs2]
      _ = _ := by ring
  have hfreq : a+b = ((j+k:ℤ):ℝ)*Real.pi := by dsimp [a,b]; push_cast; ring
  have hsum : j+k ≠ 0 := by dsimp [j,k]; omega
  have hsumInt : (∫ t in (0:ℝ)..1, Real.cos ((a+b)*t)) = 0 := by
    rw [hfreq]
    exact int_cos_integer_pi (j+k) hsum
  have hdiff : a-b = ((j-k:ℤ):ℝ)*Real.pi := by dsimp [a,b]; push_cast; ring
  have hdiffInt : (j-k=0) ↔ n=m := by dsimp [j,k]; omega
  have hdiffIntegral : (∫ t in (0:ℝ)..1, Real.cos ((a-b)*t)) = if n=m then 1 else 0 := by
    by_cases h : n=m
    · have hjk : j-k=0 := (hdiffInt.mpr h)
      rw [hdiff, hjk]
      simp [h]
    · have hjk : j-k ≠ 0 := fun hzero => h (hdiffInt.mp hzero)
      rw [hdiff]
      simpa [h] using int_cos_integer_pi (j-k) hjk
  calc
    (∫ t in (0:ℝ)..1, sineWave n t * sineWave m t) =
        (∫ t in (0:ℝ)..1, Real.cos ((a-b)*t) - Real.cos ((a+b)*t)) := by
          apply intervalIntegral.integral_congr
          intro t ht
          exact hpoint t
    _ = (∫ t in (0:ℝ)..1, Real.cos ((a-b)*t)) -
        (∫ t in (0:ℝ)..1, Real.cos ((a+b)*t)) := by
          have hc₁ : Continuous (fun t : ℝ => Real.cos ((a-b)*t)) := by fun_prop
          have hc₂ : Continuous (fun t : ℝ => Real.cos ((a+b)*t)) := by fun_prop
          rw [intervalIntegral.integral_sub (hc₁.intervalIntegrable 0 1)
            (hc₂.intervalIntegrable 0 1)]
    _ = if n=m then 1 else 0 := by rw [hdiffIntegral, hsumInt]; simp

end
end Landau.Sharp
