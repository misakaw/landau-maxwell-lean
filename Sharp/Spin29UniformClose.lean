module
public import Sharp.Spin29UniformBound
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option linter.style.haveILetI false

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat
namespace Tangent
open Orbit Turn
variable {d : ℕ}

private theorem clock_u_le_two {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1/4) :
    Orbit.clock.u t ≤ 2*t := by
  have hden : 0 < 1-2*t := by linarith
  have he := Real.add_one_le_exp (-2*t)
  have hprod : Real.exp (2*t)*(1-2*t) ≤ 1 := by
    calc
      _ ≤ Real.exp (2*t)*Real.exp (-2*t) :=
        mul_le_mul_of_nonneg_left (by linarith : 1-2*t ≤ Real.exp (-2*t))
          (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hexp : Real.exp (2*t) ≤ 1/(1-2*t) := by
    apply (le_div_iff₀ hden).2
    nlinarith [hprod]
  have hfrac : 1/(1-2*t) ≤ 1+4*t := by
    apply (div_le_iff₀ hden).2
    nlinarith [ht0,ht]
  change (Real.exp (2*t)-1)/2 ≤ 2*t
  linarith

private theorem missing_cold_eq_one {d : ℕ} (k i j : Fin d)
    (h : missing k i j ≠ 0) : missing k i j = 1 := by
  by_cases hik : i = k
  · subst i
    simp [missing,star,off] at h
  by_cases hjk : j = k
  · subst j
    simp [missing,star,off] at h
  by_cases hij : i = j
  · subst j
    simp [missing,star,off] at h
  simp [missing,star,off,hik,hjk,hij]

private theorem missing_sum_le_sq {d : ℕ} (k : Fin d) :
    (∑ i, ∑ j, missing k i j) ≤ (d:ℝ)^2 := by
  calc
    _ ≤ ∑ i, ∑ j, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have h := Turn.missing_nonneg k i j
      unfold missing star off at h ⊢
      split_ifs <;> norm_num at h ⊢
    _ = (d:ℝ)^2 := by
      simp [Finset.sum_const, Fintype.card_fin]
      ring

private theorem cold_pair_scaled_bound {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι]
    {B : Cloud ι d} {t : ℝ} (hd : 3 ≤ d) (ht : 0 < t) (ht1 : t ≤ 1/2)
    (hs : Standard B.start) (hr : Rich B.start) (k : Fin d)
    (hk : ∀ q, diagonal B.start q ≤ diagonal B.start k)
    (hExp : 1/2 ≤ Real.exp (-fast d*t/2)) (hδ : diffusivity B.start k ≤ scale t)
    {i j : Fin d} (hik : i ≠ k) (hjk : j ≠ k) (hij : i ≠ j) :
    ∑ label, B.p label *
      (∫ x, (rot i j (tagLogKernel B 0 t label) x)^2
        ∂law (tagLogKernel B 0 t label)) ≤
      (256*order d+1152*t)*diffusivity B.start k/t := by
  have hpair := cold_pair_average_bound hd ht ht1 hs hr k hk hExp hik hjk hij
  have hq : 0 < order d := order_pos (by omega : 2 ≤ d)
  have hδ0 : 0 ≤ diffusivity B.start k := hs.diffusivity_nonneg (by omega) k
  have hsum : (∑ q ∈ Finset.univ.erase k, diagonal B.start q) =
      (d:ℝ)-diagonal B.start k := by
    have he := Finset.add_sum_erase Finset.univ (diagonal B.start) (Finset.mem_univ k)
    rw [hs.trace] at he
    linarith
  have hi' : diagonal B.start i ≤
      ∑ q ∈ Finset.univ.erase k, diagonal B.start q :=
    Finset.single_le_sum (fun q _ => hs.diag_nonneg q)
      (Finset.mem_erase.mpr ⟨hik,Finset.mem_univ i⟩)
  have hj' : diagonal B.start j ≤
      ∑ q ∈ Finset.univ.erase k, diagonal B.start q :=
    Finset.single_le_sum (fun q _ => hs.diag_nonneg q)
      (Finset.mem_erase.mpr ⟨hjk,Finset.mem_univ j⟩)
  have hdk : (d:ℝ)-diagonal B.start k = order d*diffusivity B.start k := by
    unfold diffusivity
    field_simp [ne_of_gt hq]
  have hdiag : diagonal B.start i+diagonal B.start j ≤
      2*order d*diffusivity B.start k := by
    rw [hsum,hdk] at hi' hj'
    nlinarith
  have hgap := (Turn.line_cold_geometry_bounds (by omega) hs hk hik hjk).2
  have hgap' : (diffusivity B.start i-diffusivity B.start j)^2 ≤
      2*diffusivity B.start k^2 := by
    have hmul := mul_le_mul_of_nonneg_left hdiag hδ0
    have hcomp : order d*(diffusivity B.start i-diffusivity B.start j)^2 ≤
        diffusivity B.start k*(2*order d*diffusivity B.start k) := hgap.trans hmul
    have heq : diffusivity B.start k*(2*order d*diffusivity B.start k) =
        (2*diffusivity B.start k^2)*order d := by ring
    rw [heq] at hcomp
    have hcomp' : (diffusivity B.start i-diffusivity B.start j)^2*order d ≤
        (2*diffusivity B.start k^2)*order d := by nlinarith [hcomp]
    exact le_of_mul_le_mul_right hcomp' hq
  have hpair' : 2*(64*(diagonal B.start i+diagonal B.start j+
      (diffusivity B.start i-diffusivity B.start j)^2)+
      8*(diffusivity B.start i-diffusivity B.start j)^2)/t ≤
      (256*order d+576*diffusivity B.start k)*diffusivity B.start k/t := by
    have hnum := add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add hdiag hgap') (by norm_num : (0:ℝ) ≤ 64))
      (mul_le_mul_of_nonneg_left hgap' (by norm_num : (0:ℝ) ≤ 8))
    apply (div_le_div_iff₀ ht ht).2
    nlinarith [hnum]
  have htiny : diffusivity B.start k ≤ 2*t := hδ.trans ?_
  · have hcoeff : 256*order d+576*diffusivity B.start k ≤ 256*order d+1152*t := by
      nlinarith [htiny]
    have hmul := mul_le_mul_of_nonneg_right hcoeff hδ0
    apply hpair.trans
    apply (div_le_div_iff₀ ht ht).2
    nlinarith [hpair',hmul]
  · unfold scale
    have he := Real.add_one_le_exp (-2*t)
    linarith

private theorem spin_total_bound {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι]
    {B : Cloud ι d} {t : ℝ} (hd : 3 ≤ d) (ht : 0 < t) (ht1 : t ≤ 1/2)
    (hs : Standard B.start) (hr : Rich B.start) (k : Fin d)
    (hk : ∀ q, diagonal B.start q ≤ diagonal B.start k)
    (hExp : 1/2 ≤ Real.exp (-fast d*t/2))
    (hδ : diffusivity B.start k ≤ scale t) :
    totalSpin B (tagLogKernel B 0 t) k ≤
      (d:ℝ)^2*(256+1152*t/order d)*diffusivity B.start k/t := by
  let pairAvg (i j : Fin d) := ∑ label, B.p label *
    (∫ x, (rot i j (tagLogKernel B 0 t label) x)^2
      ∂law (tagLogKernel B 0 t label))
  let P : ℝ := (256*order d+1152*t)*diffusivity B.start k/t
  have hq : 0 < order d := order_pos (by omega : 2 ≤ d)
  have hP : 0 ≤ P := by
    dsimp [P]
    exact div_nonneg (mul_nonneg (by positivity) (hs.diffusivity_nonneg (by omega) k)) ht.le
  have hpairs : ∀ i j, missing k i j * pairAvg i j ≤ missing k i j * P := by
    intro i j
    by_cases hm : missing k i j = 0
    · simp [hm]
    have hmeq := missing_cold_eq_one k i j hm
    have hcold : i ≠ k ∧ j ≠ k ∧ i ≠ j := by
      constructor
      · intro h
        subst i
        have : missing k k j = 0 := by simp [missing,star,off]
        exact hm this
      constructor
      · intro h
        subst j
        have : missing k i k = 0 := by simp [missing,star,off]
        exact hm this
      · intro h
        subst j
        have : missing k i i = 0 := by simp [missing,star,off]
        exact hm this
    have havg := cold_pair_scaled_bound hd ht ht1 hs hr k hk hExp hδ
      hcold.1 hcold.2.1 hcold.2.2
    rw [hmeq]
    dsimp [pairAvg,P]
    simpa using havg
  have hspinEq : totalSpin B (tagLogKernel B 0 t) k =
      (1/order d)*∑ i, ∑ j, missing k i j*pairAvg i j := by
    unfold totalSpin spinInfo pairAvg
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro label _
    ring
  have hterms : (∑ i, ∑ j, missing k i j*pairAvg i j) ≤
      (∑ i, ∑ j, missing k i j)*P := by
    calc
      _ ≤ ∑ i, ∑ j, missing k i j*P := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        exact hpairs i j
    _ = _ := by
      calc
        _ = ∑ i, (∑ j, missing k i j)*P := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_mul]
        _ = _ := by rw [← Finset.sum_mul]
  have hcount := missing_sum_le_sq k
  rw [hspinEq]
  have hmain : (1/order d)*∑ i, ∑ j, missing k i j*pairAvg i j ≤
      (1/order d)*(d:ℝ)^2*P := by
    have hcountP := mul_le_mul_of_nonneg_right hcount hP
    have hh := hterms.trans hcountP
    have hrec : 0 ≤ 1/order d := (one_div_nonneg.mpr hq.le)
    have hmul := mul_le_mul_of_nonneg_left hh hrec
    calc
      _ ≤ (1/order d)*((d:ℝ)^2*P) := by nlinarith [hmul]
      _ = _ := by ring
  calc
    _ ≤ (1/order d)*(d:ℝ)^2*P := hmain
    _ = (d:ℝ)^2*(256+1152*t/order d)*diffusivity B.start k/t := by
      dsimp [P]
      field_simp [ne_of_gt hq]

theorem spin [NeZero d] (hd : 3 ≤ d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Tangent.SpinBound d t := by
  let ε : ℝ := 1/(1000000*(d:ℝ)^2)
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  filter_upwards [Ioc_mem_nhdsGT hε] with t ht
  intro ι inst B hs k hk hδ
  have hd2 : 2 ≤ d := by omega
  have htpos : 0 < t := ht.1
  have hr : Rich B.start := Dual.rich hd2 hs
  have htSmall : t ≤ ε := ht.2
  change t ≤ 1/(1000000*(d:ℝ)^2) at htSmall
  have ht1 : t ≤ 1/2 := by
    have hdreal : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hd2r : (1:ℝ) ≤ (d:ℝ)^2 := by nlinarith
    have htTiny : t ≤ 1/1000000 := by
      have hden : 0 < 1000000*(d:ℝ)^2 := by positivity
      have hh := (le_div_iff₀ hden).1 htSmall
      nlinarith [hh,hd2r]
    linarith
  have hfast : fast d ≤ 5 := by
    unfold fast
    have hq : 2 ≤ order d := by
      have hdeq : (d:ℝ) = order d+1 := by simp [order]
      have hdreal : (3:ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hp : 0 < order d := order_pos hd2
    have hfrac : 2/order d ≤ 1 := (div_le_one hp).2 (by linarith)
    linarith
  have hExp : 1/2 ≤ Real.exp (-fast d*t/2) := by
    have he := Real.add_one_le_exp (-fast d*t/2)
    have harg : fast d*t/2 ≤ 1/2 := by
      have hfast' : fast d*t ≤ 5*t := mul_le_mul_of_nonneg_right hfast htpos.le
      have hdreal : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      have hd2r : (1:ℝ) ≤ (d:ℝ)^2 := by nlinarith
      have hden : 0 < 1000000*(d:ℝ)^2 := by positivity
      have htTiny : t ≤ 1/1000000 := by
        have hh := (le_div_iff₀ hden).1 htSmall
        nlinarith [hh,hd2r]
      nlinarith [hfast',htTiny]
    linarith
  have htQuarter : t ≤ 1/4 := by
    have hdreal : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hd2r : (1:ℝ) ≤ (d:ℝ)^2 := by nlinarith
    have hden : 0 < 1000000*(d:ℝ)^2 := by positivity
    have heps : 1/(1000000*(d:ℝ)^2) ≤ 1/4 := by
      rw [div_le_iff₀ hden]
      nlinarith [hd2r]
    exact htSmall.trans heps
  have hu : Orbit.clock.u t ≤ 2*t := clock_u_le_two htpos.le htQuarter
  have hspin := spin_total_bound hd htpos ht1 hs hr k hk hExp hδ
  have hq : 0 < order d := order_pos hd2
  have hbound : Orbit.clock.u t*totalSpin B (tagLogKernel B 0 t) k ≤
      (512*(d:ℝ)^2+2304*(d:ℝ)^2*t/order d)*diffusivity B.start k := by
    have hsi (label : ι) : 0 ≤ spinInfo k (tagLogKernel B 0 t label) := by
      unfold spinInfo
      apply mul_nonneg (one_div_nonneg.mpr (order_pos hd2).le)
      apply Finset.sum_nonneg
      intro i _
      apply Finset.sum_nonneg
      intro j _
      apply mul_nonneg (Turn.missing_nonneg k i j)
      exact integral_nonneg (fun x => sq_nonneg (rot i j (tagLogKernel B 0 t label) x))
    have hspin0 : 0 ≤ totalSpin B (tagLogKernel B 0 t) k := by
      unfold totalSpin
      apply Finset.sum_nonneg
      intro label _
      exact mul_nonneg (B.positive label).le (hsi label)
    have hclockspin : Orbit.clock.u t*totalSpin B (tagLogKernel B 0 t) k ≤
        (2*t)*((d:ℝ)^2*(256+1152*t/order d)*diffusivity B.start k/t) := by
      calc
        _ ≤ (2*t)*totalSpin B (tagLogKernel B 0 t) k :=
          mul_le_mul_of_nonneg_right hu hspin0
        _ ≤ (2*t)*((d:ℝ)^2*(256+1152*t/order d)*diffusivity B.start k/t) :=
          mul_le_mul_of_nonneg_left hspin (by positivity)
    calc
      _ ≤ (2*t)*((d:ℝ)^2*(256+1152*t/order d)*diffusivity B.start k/t) := hclockspin
      _ = _ := by
        field_simp [ne_of_gt htpos,ne_of_gt hq]
        ring
  have hsmall : t*(512*(d:ℝ)^2+2304*(d:ℝ)^2*t/order d) ≤ 1/100 := by
    have hdreal : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    have hdeq : (d:ℝ) = order d+1 := by simp [order]
    have hdreal3 : (3:ℝ) ≤ d := by exact_mod_cast hd
    have hq : 1 ≤ order d := by linarith
    have ht0 : 0 ≤ t := htpos.le
    have htD : (d:ℝ)^2*t ≤ 1/1000000 := by
      have hd2r : (1:ℝ) ≤ (d:ℝ)^2 := by nlinarith [hdreal]
      have hden : 0 < 1000000*(d:ℝ)^2 := by positivity
      have hmul := (le_div_iff₀ hden).1 htSmall
      nlinarith [hmul]
    have htSq : (d:ℝ)^2*t^2 ≤ 1/1000000 := by
      have htle : t ≤ 1 := by linarith [ht1]
      have hh := mul_le_mul_of_nonneg_left htle (mul_nonneg (sq_nonneg (d:ℝ)) htpos.le)
      nlinarith [htD,hh]
    have hsecond : (d:ℝ)^2*t^2/order d ≤ 1/1000000 := by
      apply (div_le_iff₀ (order_pos hd2)).2
      have hq1 : 1 ≤ order d := by have := order_pos hd2; linarith
      nlinarith [htSq]
    have hsum : 512*((d:ℝ)^2*t)+2304*((d:ℝ)^2*t^2/order d) ≤
        1/100 := by nlinarith [htD,hsecond]
    calc
      _ = 512*((d:ℝ)^2*t)+2304*((d:ℝ)^2*t^2/order d) := by ring
      _ ≤ _ := hsum
  have hfinal : (512*(d:ℝ)^2+2304*(d:ℝ)^2*t/order d)*diffusivity B.start k ≤
      (1/100)*(diffusivity B.start k/t) := by
    have hδ0 := hs.diffusivity_nonneg hd2 k
    have hmul := mul_le_mul_of_nonneg_right hsmall hδ0
    rw [show (1/100)*(diffusivity B.start k/t) =
      ((1/100)*diffusivity B.start k)/t by ring]
    apply (le_div_iff₀ htpos).2
    nlinarith [hmul]
  exact hbound.trans hfinal

end Tangent
end SplitHeat
end Dual
end
end Landau.Sharp
