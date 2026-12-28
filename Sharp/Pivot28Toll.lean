module
public import Sharp.Pivot28Data
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular
namespace Prompt.Pivot
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {t : ℝ}

private theorem star_hot_row (f : Fin 3 → ℝ) (k : Fin 3) :
    (∑ j, star k j k * f j) = others f k := by
  fin_cases k <;> norm_num [Fin.sum_univ_succ, star, off, others] <;> ring

private theorem star_hot_sq_row (f : Fin 3 → ℝ) (k : Fin 3) :
    (∑ j, (star k j k)^2 * f j) = others f k := by
  fin_cases k <;> norm_num [Fin.sum_univ_succ, star, off, others] <;> ring

private theorem star_cold_row (f : Fin 3 → ℝ) (k i : Fin 3) (hi : i ≠ k) :
    (∑ j, star k j i * f j) = f k := by
  fin_cases k <;> fin_cases i <;> norm_num [Fin.sum_univ_succ, star, off, others] at *

private theorem star_cold_sq_row (f : Fin 3 → ℝ) (k i : Fin 3) (hi : i ≠ k) :
    (∑ j, (star k j i)^2 * f j) = f k := by
  fin_cases k <;> fin_cases i <;> norm_num [Fin.sum_univ_succ, star, off, others] at *

private theorem drift_hot (k : Fin 3) : drift (star k) k = 2 := by
  fin_cases k <;> norm_num [Fin.sum_univ_succ, drift, star, off, order]

private theorem drift_cold (k i : Fin 3) (hi : i ≠ k) : drift (star k) i = 3/2 := by
  fin_cases k <;> fin_cases i <;> norm_num [Fin.sum_univ_succ, drift, star, off, order] at *

private theorem thermal_eq (t : ℝ) :
    thermalFactor 3 t = R (Axial.timeX t) := by
  unfold thermalFactor
  have hr : relaxationRate 3 = 6 := by norm_num [relaxationRate, order]
  rw [hr]
  rw [show -(6:ℝ) * t = (6:ℝ) * (-t) by ring]
  change Real.exp (((6:ℕ):ℝ) * (-t)) = _
  rw [Real.exp_natCast_mul]
  simp [R, y, Axial.timeX]

private theorem diag_pair (hs : Standard μ₀) (i j k : Fin 3)
    (hi : i ≠ k) (hj : j ≠ k) (he : i ≠ j) :
    diagonal μ₀ i + diagonal μ₀ j = 2 * diffusivity μ₀ k := by
  have htrace := hs.trace
  have hdk : diagonal μ₀ k = 3 - 2 * diffusivity μ₀ k := by
    unfold diffusivity order
    ring
  fin_cases k <;> fin_cases i <;> fin_cases j
  all_goals
    simp_all [Fin.sum_univ_succ]
  all_goals nlinarith [htrace]

private theorem prescribed_hot (_hs : Standard μ₀) (t : ℝ) (k : Fin 3) :
    prescribed μ₀ t k = 1 - z (Axial.timeX t) (diffusivity μ₀ k) := by
  rw [prescribed, thermal_eq]
  unfold diffusivity order z
  ring

private theorem clock_hot (_hs : Standard μ₀) (t : ℝ) (k : Fin 3) :
    clockTemp μ₀ t k = 1 + 2*z (Axial.timeX t) (diffusivity μ₀ k) := by
  rw [clockTemp, thermal_eq]
  unfold diffusivity order z
  ring

private theorem clock_others (hs : Standard μ₀) (t : ℝ) (k : Fin 3) :
    others (clockTemp μ₀ t) k = 2 - 2*z (Axial.timeX t) (diffusivity μ₀ k) := by
  have htrace := Delta.trace_temp hs t
  have hhot := clock_hot hs t k
  have hsplit : clockTemp μ₀ t k + others (clockTemp μ₀ t) k =
      ∑ n : Fin 3, clockTemp μ₀ t n := by
    unfold others
    ring
  rw [htrace, hhot] at hsplit
  linear_combination hsplit

private theorem tempHalf_hot (hs : Standard μ₀) (t : ℝ) (k : Fin 3) :
    tempHalf μ₀ t k = -6*z (Axial.timeX t) (diffusivity μ₀ k) := by
  rw [tempHalf_eq, clock_hot hs]
  norm_num [relaxationRate, order]
  ring

private theorem tempHalf_others (hs : Standard μ₀) (t : ℝ) (k : Fin 3) :
    others (tempHalf μ₀ t) k = 6*z (Axial.timeX t) (diffusivity μ₀ k) := by
  have hsum := Delta.tempHalf_sum hs t
  have hsplit : tempHalf μ₀ t k + others (tempHalf μ₀ t) k =
      ∑ n : Fin 3, tempHalf μ₀ t n := by
    unfold others
    ring
  rw [hsum, tempHalf_hot hs t k] at hsplit
  linear_combination hsplit

private theorem demand_form (_hs : Standard μ₀) (t : ℝ) (k n : Fin 3) :
    demand μ₀ t (Axial.timeX t) (y (Axial.timeX t))
      (heat (Axial.timeX t) (diffusivity μ₀ k))
      (hRate (Axial.timeX t) (diffusivity μ₀ k)) n =
      linear (Axial.timeX t) * prescribed μ₀ t n +
        source (Axial.timeX t) (diffusivity μ₀ k) := by
  unfold demand driftRate order linear source hRate
  unfold y
  ring

private theorem demand_hot (hs : Standard μ₀) (t : ℝ) (k : Fin 3) :
    demand μ₀ t (Axial.timeX t) (y (Axial.timeX t))
      (heat (Axial.timeX t) (diffusivity μ₀ k))
      (hRate (Axial.timeX t) (diffusivity μ₀ k)) k =
      (2+30*diffusivity μ₀ k)*y (Axial.timeX t) * (1-z (Axial.timeX t) (diffusivity μ₀ k)) := by
  rw [demand_form hs, prescribed_hot hs]
  unfold linear source y
  ring

private theorem load_others (μ : Measure (Space 3)) (t x H : ℝ) (k : Fin 3) :
    others (load μ k t x H 0) k = x*others (tempHalf μ t) k + 2*H := by
  unfold load others
  simp only [zero_mul, add_zero]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hconst : (∑ _n : Fin 3, H) = 3*H := by simp
  rw [hconst]
  ring

private theorem pair_others (f : Fin 3 → ℝ) (i j k : Fin 3)
    (hi : i ≠ k) (hj : j ≠ k) (he : i ≠ j) :
    f i + f j = others f k := by
  fin_cases k <;> fin_cases i <;> fin_cases j
  all_goals simp_all [others, Fin.sum_univ_succ]
  all_goals ring

private theorem tax_hot (hs : Standard μ₀) (t : ℝ) (ht : 0 < t) (k : Fin 3) :
    tax μ₀ k t (Axial.timeX t) (y (Axial.timeX t))
      (heat (Axial.timeX t) (diffusivity μ₀ k))
      (hRate (Axial.timeX t) (diffusivity μ₀ k)) 0 k =
      taxH (Axial.timeX t) (diffusivity μ₀ k) := by
  let x := Axial.timeX t
  let δ := diffusivity μ₀ k
  let H := heat x δ
  have hM : prescribed μ₀ t k = 1-z x δ := by
    dsimp [x, δ]
    exact prescribed_hot hs t k
  have hD : demand μ₀ t x (y x) H (hRate x δ) k = (2+30*δ)*y x*(1-z x δ) := by
    dsimp [x, δ, H]
    exact demand_hot hs t k
  have hpos : 0 < 1-z x δ := by
    rw [← hM]
    exact prescribed_strict (by omega) hs ht k
  unfold tax
  rw [hD, hM, star_hot_sq_row, star_hot_row, drift_hot k]
  rw [clock_others hs t k, load_others μ₀ t x H k, tempHalf_others hs t k]
  unfold load
  rw [tempHalf_hot hs t k]
  unfold taxH
  dsimp [x, δ, H]
  field_simp
  norm_num [order]
  ring_nf
  simp

private theorem prescribed_cold_sum (hs : Standard μ₀) (t : ℝ)
    (k i j : Fin 3) (hi : i ≠ k) (hj : j ≠ k) (he : i ≠ j) :
    prescribed μ₀ t i + prescribed μ₀ t j =
      2 + z (Axial.timeX t) (diffusivity μ₀ k) := by
  have hdiag := diag_pair hs i j k hi hj he
  have hdiff : diffusivity μ₀ i + diffusivity μ₀ j = 3 - diffusivity μ₀ k := by
    unfold diffusivity order at hdiag ⊢
    norm_num at hdiag ⊢
    nlinarith [hdiag]
  rw [prescribed, prescribed, thermal_eq]
  rw [z]
  linear_combination (R (Axial.timeX t)) * hdiff

private theorem cold_pair_load (hs : Standard μ₀) (t : ℝ)
    (k i j : Fin 3) (hi : i ≠ k) (hj : j ≠ k) (he : i ≠ j) :
    load μ₀ k t (Axial.timeX t) (heat (Axial.timeX t) (diffusivity μ₀ k)) 0 i +
      load μ₀ k t (Axial.timeX t) (heat (Axial.timeX t) (diffusivity μ₀ k)) 0 j =
      Axial.timeX t * (6*z (Axial.timeX t) (diffusivity μ₀ k)) +
        2*heat (Axial.timeX t) (diffusivity μ₀ k) := by
  rw [pair_others _ i j k hi hj he, load_others, tempHalf_others hs]

private theorem tax_cold_sum_eq (hs : Standard μ₀) (t : ℝ) (ht : 0 < t)
    (k i j : Fin 3) (hi : i ≠ k) (hj : j ≠ k) (he : i ≠ j) :
    tax μ₀ k t (Axial.timeX t) (y (Axial.timeX t))
      (heat (Axial.timeX t) (diffusivity μ₀ k))
      (hRate (Axial.timeX t) (diffusivity μ₀ k)) 0 i +
    tax μ₀ k t (Axial.timeX t) (y (Axial.timeX t))
      (heat (Axial.timeX t) (diffusivity μ₀ k))
      (hRate (Axial.timeX t) (diffusivity μ₀ k)) 0 j =
    ((2 + z (Axial.timeX t) (diffusivity μ₀ k))/2) *
        (linear (Axial.timeX t))^2 +
      2*linear (Axial.timeX t)*source (Axial.timeX t) (diffusivity μ₀ k) +
      (y (Axial.timeX t))^2/2 *
        (1 + 2*z (Axial.timeX t) (diffusivity μ₀ k)) -
      30*y (Axial.timeX t)*Axial.timeX t*z (Axial.timeX t) (diffusivity μ₀ k) -
      4*y (Axial.timeX t)*heat (Axial.timeX t) (diffusivity μ₀ k) +
      (source (Axial.timeX t) (diffusivity μ₀ k))^2/2 *
        (1/prescribed μ₀ t i + 1/prescribed μ₀ t j) := by
  let x := Axial.timeX t
  let δ := diffusivity μ₀ k
  let H := heat x δ
  have hMi : prescribed μ₀ t i = 1 + R x*(diffusivity μ₀ i - 1) := by
    unfold prescribed
    rw [thermal_eq]
  have hMj : prescribed μ₀ t j = 1 + R x*(diffusivity μ₀ j - 1) := by
    unfold prescribed
    rw [thermal_eq]
  have hsumM : prescribed μ₀ t i + prescribed μ₀ t j = 2+z x δ := by
    dsimp [x, δ]
    exact prescribed_cold_sum hs t k i j hi hj he
  have hposI : 0 < prescribed μ₀ t i := prescribed_strict (by omega) hs ht i
  have hposJ : 0 < prescribed μ₀ t j := prescribed_strict (by omega) hs ht j
  have hDi : demand μ₀ t x (y x) H (hRate x δ) i =
      linear x*prescribed μ₀ t i + source x δ := by
    dsimp [x, δ, H]
    exact demand_form hs t k i
  have hDj : demand μ₀ t x (y x) H (hRate x δ) j =
      linear x*prescribed μ₀ t j + source x δ := by
    dsimp [x, δ, H]
    exact demand_form hs t k j
  have hLoadSum : load μ₀ k t x H 0 i + load μ₀ k t x H 0 j =
      x*(6*z x δ)+2*H := by
    dsimp [x, δ, H]
    exact cold_pair_load hs t k i j hi hj he
  have hLoadHot : load μ₀ k t x H 0 k = x*(-6*z x δ)+H := by
    unfold load
    dsimp [x, δ, H]
    rw [tempHalf_hot hs t k]
    simp
  dsimp [x, δ, H] at hLoadHot hLoadSum
  have hQuad :
      (linear x*prescribed μ₀ t i + source x δ)^2/(2*prescribed μ₀ t i) +
      (linear x*prescribed μ₀ t j + source x δ)^2/(2*prescribed μ₀ t j) =
      (prescribed μ₀ t i + prescribed μ₀ t j)/2*(linear x)^2 +
      2*linear x*source x δ +
      (source x δ)^2/2*(1/prescribed μ₀ t i + 1/prescribed μ₀ t j) := by
    field_simp [hposI.ne', hposJ.ne']
    ring
  have hCross :
      2*y x*(1/order 3*load μ₀ k t x H 0 k - 3/2*load μ₀ k t x H 0 i) +
      2*y x*(1/order 3*load μ₀ k t x H 0 k - 3/2*load μ₀ k t x H 0 j) =
      -30*y x*x*z x δ - 4*y x*H := by
    have hq : order 3 = 2 := by norm_num [order]
    rw [hq]
    calc
      _ = y x*(2*load μ₀ k t x H 0 k -
          3*(load μ₀ k t x H 0 i + load μ₀ k t x H 0 j)) := by ring
      _ = _ := by rw [hLoadHot, hLoadSum]; ring
  unfold tax
  rw [hDi, hDj, star_cold_sq_row _ k i hi, star_cold_sq_row _ k j hj,
      star_cold_row _ k i hi, star_cold_row _ k j hj,
      drift_cold k i hi, drift_cold k j hj]
  rw [clock_hot hs t k]
  norm_num [order]
  rw [← hsumM]
  norm_num [order] at hCross
  linear_combination hQuad + hCross

private theorem inverse_pair_scalar (r δ : ℝ) (hr : 0 ≤ r)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1/5) :
    (2+(1-δ)*r)/((1+r/2)*(1+(1/2-δ)*r)) ≤
      (4*(10+3*r)+20*δ*r)/((2+r)*(10+3*r)) := by
  have hR : 0 < 2+r := by linarith
  have hTen : 0 < 10+3*r := by positivity
  have hA : 0 < 1+r/2 := by linarith
  have hδcoef : 0 < 1/2-δ := by linarith
  have hB : 0 < 1+(1/2-δ)*r := by positivity
  have hCcoef : 0 < 1-2*δ := by linarith
  have hC : 0 < 2+(1-2*δ)*r := by positivity
  have hbase : (1+r/2)*(1+(1/2-δ)*r) =
      (2+r)*(2+(1-2*δ)*r)/4 := by ring
  have hmargin : 0 ≤ 8*δ*(1-5*δ)*r^2 := by
    have hδcoef' : 0 ≤ 1-5*δ := by linarith
    positivity
  have hcmp : 4*(2+(1-δ)*r)*(10+3*r) ≤
      (4*(10+3*r)+20*δ*r)*(2+(1-2*δ)*r) := by
    nlinarith [hmargin]
  have hinner : (4*(2+(1-δ)*r))/(2+(1-2*δ)*r) ≤
      (4*(10+3*r)+20*δ*r)/(10+3*r) :=
    (div_le_div_iff₀ hC hTen).2 hcmp
  calc
    (2+(1-δ)*r)/((1+r/2)*(1+(1/2-δ)*r)) =
        ((4*(2+(1-δ)*r))/(2+(1-2*δ)*r))/(2+r) := by
      rw [hbase]
      field_simp
    _ ≤ ((4*(10+3*r)+20*δ*r)/(10+3*r))/(2+r) :=
      (div_le_div_iff₀ hR hR).2
        (mul_le_mul_of_nonneg_right hinner hR.le)
    _ = (4*(10+3*r)+20*δ*r)/((2+r)*(10+3*r)) := by
      field_simp

private theorem cold_inverse_bound (hs : Standard μ₀) (t : ℝ) (ht : 0 < t)
    (hδ : diffusivity μ₀ k ≤ 1/5) (i j : Fin 3)
    (hi : i ≠ k) (hj : j ≠ k) (he : i ≠ j) :
    1/prescribed μ₀ t i + 1/prescribed μ₀ t j ≤
      invNum (Axial.timeX t) (diffusivity μ₀ k)/den (Axial.timeX t) := by
  let x := Axial.timeX t
  let δ := diffusivity μ₀ k
  have hR : 0 ≤ R x := by unfold R; positivity
  have hδ0 : 0 ≤ δ := by
    dsimp [δ]
    exact hs.diffusivity_nonneg (by omega) k
  have hδ1 : δ ≤ 1/5 := hδ
  have hdiag := diag_pair hs i j k hi hj he
  have hPi : prescribed μ₀ t i = 1+R x*(1-diagonal μ₀ i)/2 := by
    unfold prescribed
    rw [thermal_eq]
    unfold diffusivity order
    ring
  have hPj : prescribed μ₀ t j = 1+R x*(1-diagonal μ₀ j)/2 := by
    unfold prescribed
    rw [thermal_eq]
    unfold diffusivity order
    ring
  have hsumM : prescribed μ₀ t i + prescribed μ₀ t j = 2+z x δ := by
    dsimp [x, δ]
    exact prescribed_cold_sum hs t k i j hi hj he
  have hposI : 0 < prescribed μ₀ t i := prescribed_strict (by omega) hs ht i
  have hposJ : 0 < prescribed μ₀ t j := prescribed_strict (by omega) hs ht j
  have hbase : 0 < (1+R x/2)*(1+(1/2-δ)*R x) := by
    have hc : 0 < 1/2-δ := by linarith
    positivity
  have hprodId : prescribed μ₀ t i*prescribed μ₀ t j =
      (1+R x/2)*(1+(1/2-δ)*R x) + (R x)^2/4*(diagonal μ₀ i*diagonal μ₀ j) := by
    rw [hPi, hPj]
    calc
      _ = (1+R x/2)^2 - (R x/2)*(diagonal μ₀ i+diagonal μ₀ j)*(1+R x/2) +
          (R x)^2/4*(diagonal μ₀ i*diagonal μ₀ j) := by ring
      _ = _ := by rw [hdiag]; ring
  have hprod : (1+R x/2)*(1+(1/2-δ)*R x) ≤
      prescribed μ₀ t i*prescribed μ₀ t j := by
    rw [hprodId]
    have hai : 0 ≤ diagonal μ₀ i := hs.diag_nonneg i
    have haj : 0 ≤ diagonal μ₀ j := hs.diag_nonneg j
    have hnn : 0 ≤ (R x)^2/4*(diagonal μ₀ i*diagonal μ₀ j) := by
      positivity
    linarith
  have hnum : 0 < prescribed μ₀ t i+prescribed μ₀ t j := add_pos hposI hposJ
  have hratio : (prescribed μ₀ t i+prescribed μ₀ t j)/
      (prescribed μ₀ t i*prescribed μ₀ t j) ≤
      (prescribed μ₀ t i+prescribed μ₀ t j)/((1+R x/2)*(1+(1/2-δ)*R x)) :=
    (div_le_div_iff₀ (mul_pos hposI hposJ) hbase).2
      (mul_le_mul_of_nonneg_left hprod hnum.le)
  have hrec : 1/prescribed μ₀ t i+1/prescribed μ₀ t j =
      (prescribed μ₀ t i+prescribed μ₀ t j)/
        (prescribed μ₀ t i*prescribed μ₀ t j) := by
    field_simp [hposI.ne', hposJ.ne']
    ring
  have hsc := inverse_pair_scalar (R x) δ hR hδ0 hδ1
  calc
    1/prescribed μ₀ t i+1/prescribed μ₀ t j = _ := hrec
    _ ≤ (prescribed μ₀ t i+prescribed μ₀ t j)/
        ((1+R x/2)*(1+(1/2-δ)*R x)) := hratio
    _ = (2+z x δ)/((1+R x/2)*(1+(1/2-δ)*R x)) := by rw [hsumM]
    _ ≤ invNum x δ/den x := by simpa [invNum, den, z] using hsc

theorem charge_bounds (hn : Standard μ₀) (ht : 0 < t)
    (hδ : diffusivity μ₀ k ≤ 1/5) (hi : i ≠ k) (hj : j ≠ k) (he : i ≠ j) :
    charge μ₀ k t k = taxH (Axial.timeX t) (diffusivity μ₀ k) ∧
    charge μ₀ k t i + charge μ₀ k t j ≤
      taxC (Axial.timeX t) (diffusivity μ₀ k) := by
  constructor
  · unfold charge
    exact tax_hot hn t ht k
  · let x := Axial.timeX t
    let δ := diffusivity μ₀ k
    have htax := tax_cold_sum_eq hn t ht k i j hi hj he
    have hrec := cold_inverse_bound hn t ht hδ i j hi hj he
    have hcoef : 0 ≤ (source x δ)^2/2 := by positivity
    have hlast := mul_le_mul_of_nonneg_left hrec hcoef
    have hexpand : taxC x δ =
        ((2+z x δ)/2)*(linear x)^2 + 2*linear x*source x δ +
          (y x)^2/2*(1+2*z x δ) - 30*y x*x*z x δ - 4*y x*heat x δ +
          (source x δ)^2/2*(invNum x δ/den x) := by
      unfold taxC taxCNum
      field_simp [den_pos x |>.ne']
    let B := ((2+z x δ)/2)*(linear x)^2 + 2*linear x*source x δ +
        (y x)^2/2*(1+2*z x δ) - 30*y x*x*z x δ - 4*y x*heat x δ
    have htaxB : charge μ₀ k t i + charge μ₀ k t j =
        B + (source x δ)^2/2*(1/prescribed μ₀ t i+1/prescribed μ₀ t j) := by
      simpa [B, charge, x, δ] using htax
    have htaxC : taxC x δ = B +
        (source x δ)^2/2*(invNum x δ/den x) := by
      simpa [B] using hexpand
    calc
      charge μ₀ k t i + charge μ₀ k t j = _ := htaxB
      _ ≤ B + (source x δ)^2/2*(invNum x δ/den x) := add_le_add_right hlast B
      _ = taxC x δ := htaxC.symm

#print axioms charge_bounds

end Prompt.Pivot
end Dual
end
end Landau.Sharp
