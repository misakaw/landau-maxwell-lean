module
public import Sharp.Spin29UniformSpin
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat
namespace Tangent
open Orbit Turn

private theorem clock_u_le_two {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1/4) :
    Orbit.clock.u t ≤ 2*t := by
  have harg : 0 ≤ 2*t := by positivity
  have hden : 0 < 1-2*t := by linarith
  have hexpneg : 1-2*t ≤ Real.exp (-2*t) := by
    have he := Real.add_one_le_exp (-2*t)
    linarith
  have hprod : Real.exp (2*t)*(1-2*t) ≤ 1 := by
    calc
      _ ≤ Real.exp (2*t)*Real.exp (-2*t) :=
        mul_le_mul_of_nonneg_left hexpneg (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hexp : Real.exp (2*t) ≤ 1/(1-2*t) := by
    apply (le_div_iff₀ hden).2
    nlinarith [hprod]
  have hfrac : 1/(1-2*t) ≤ 1+4*t := by
    apply (div_le_iff₀ hden).2
    nlinarith [ht0,ht]
  unfold Orbit.clock
  dsimp
  linarith

theorem cold_pair_average_bound {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι]
    {B : Cloud ι d} {t : ℝ} (hd : 3 ≤ d) (ht : 0 < t) (ht1 : t ≤ 1/2)
    (hs : Standard B.start) (hr : Rich B.start) (k : Fin d)
    (hk : ∀ q, diagonal B.start q ≤ diagonal B.start k)
    (hExp : 1/2 ≤ Real.exp (-fast d*t/2))
    {i j : Fin d} (hik : i ≠ k) (hjk : j ≠ k) (hij : i ≠ j) :
    ∑ label, B.p label *
      (∫ x, (rot i j (tagLogKernel B 0 t label) x)^2
        ∂law (tagLogKernel B 0 t label)) ≤
      2*(64*(diagonal B.start i+diagonal B.start j+
        (diffusivity B.start i-diffusivity B.start j)^2)+
        8*(diffusivity B.start i-diffusivity B.start j)^2)/t := by
  have hd2 : 2 ≤ d := by omega
  have hgeom := Turn.line_cold_geometry_bounds hd2 hs hk hik hjk
  have hMcold : ∀ s ∈ Ioo (t/2) t, ∀ q, q ≠ k → 1/2 ≤ prescribed B.start s q := by
    intro s hst q hq
    exact Turn.line_cold_prescribed_lower hd2 hs hk hq (by linarith [hst.1])
  have hMhot : ∀ s ∈ Ioo (t/2) t, t ≤ prescribed B.start s k := by
    intro s hst
    exact Turn.line_hot_prescribed_lower hd2 hs ht ht1 hst.1.le
  have hpair (label : ι) := tagged_cold_pair_fisher hd ht ht1 hs hr k hk label
    hik hjk hij hExp hMhot hMcold hgeom.1
  have hsum := Finset.sum_le_sum fun label (_ : label ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hpair label) (B.positive label).le
  calc
    _ ≤ ∑ label, B.p label *
        (2*(64*((B.z label i)^2+(B.z label j)^2+
          (diffusivity B.start i-diffusivity B.start j)^2)+
          8*(diffusivity B.start i-diffusivity B.start j)^2)/t) := hsum
    _ = 2*(64*(diagonal B.start i+diagonal B.start j+
        (diffusivity B.start i-diffusivity B.start j)^2)+
        8*(diffusivity B.start i-diffusivity B.start j)^2)/t := by
      let g := (diffusivity B.start i-diffusivity B.start j)^2
      have hdiagpair : ∑ label, B.p label*((B.z label i)^2+(B.z label j)^2) =
          diagonal B.start i+diagonal B.start j := by
        calc
          _ = ∑ label, (B.p label*(B.z label i)^2+
              B.p label*(B.z label j)^2) := by
            apply Finset.sum_congr rfl
            intro label _
            ring
          _ = _ := by rw [Finset.sum_add_distrib]
          _ = _ := by rw [B.diagonal_start i,B.diagonal_start j]
      have hfactor : (∑ label, B.p label *
          (2*(64*((B.z label i)^2+(B.z label j)^2+g)+8*g)/t)) =
          (2/t)*∑ label, B.p label *
            (64*((B.z label i)^2+(B.z label j)^2)+72*g) := by
        calc
          _ = ∑ label, (2/t)*(B.p label *
              (64*((B.z label i)^2+(B.z label j)^2)+72*g)) := by
            apply Finset.sum_congr rfl
            intro label _
            ring
          _ = _ := by rw [← Finset.mul_sum]
      have hsumweighted : ∑ label, B.p label *
          (64*((B.z label i)^2+(B.z label j)^2)+72*g) =
          64*(diagonal B.start i+diagonal B.start j)+72*g := by
        calc
          _ = ∑ label, (64*(B.p label*((B.z label i)^2+(B.z label j)^2))+
              72*g*B.p label) := by
            apply Finset.sum_congr rfl
            intro label _
            ring
          _ = 64*(∑ label, B.p label*((B.z label i)^2+(B.z label j)^2))+
              72*g*(∑ label, B.p label) := by
            rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
          _ = _ := by rw [hdiagpair,B.total]; ring
      calc
        _ = (2/t)*∑ label, B.p label *
            (64*((B.z label i)^2+(B.z label j)^2)+72*g) := hfactor
        _ = (2/t)*(64*(diagonal B.start i+diagonal B.start j)+72*g) := by
          rw [hsumweighted]
        _ = _ := by dsimp [g]; ring

private theorem cold_pair_scaled_bound {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι]
    {B : Cloud ι d} {t : ℝ} (hd : 3 ≤ d) (ht : 0 < t) (ht1 : t ≤ 1/2)
    (hs : Standard B.start) (hr : Rich B.start) (k : Fin d)
    (hk : ∀ q, diagonal B.start q ≤ diagonal B.start k)
    (hExp : 1/2 ≤ Real.exp (-fast d*t/2))
    (hδ : diffusivity B.start k ≤ scale t)
    {i j : Fin d} (hik : i ≠ k) (hjk : j ≠ k) (hij : i ≠ j) :
    ∑ label, B.p label *
      (∫ x, (rot i j (tagLogKernel B 0 t label) x)^2
        ∂law (tagLogKernel B 0 t label)) ≤
      (256*order d+1152*t)*(diffusivity B.start k)/t := by
  have hpair := cold_pair_average_bound hd ht ht1 hs hr k hk hExp hik hjk hij
  have hq : 0 < order d := order_pos (by omega : 2 ≤ d)
  have hδ0 : 0 ≤ diffusivity B.start k := hs.diffusivity_nonneg (by omega) k
  have hdiag : diagonal B.start i+diagonal B.start j ≤
      2*order d*diffusivity B.start k := by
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
      (256*order d+576*diffusivity B.start k)*(diffusivity B.start k)/t := by
    have hnum := add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add hdiag hgap') (by norm_num : (0:ℝ) ≤ 64))
      (mul_le_mul_of_nonneg_left hgap' (by norm_num : (0:ℝ) ≤ 8))
    have htpos : 0 < t := ht
    apply (div_le_div_iff₀ htpos htpos).2
    nlinarith [hnum]
  have htiny : diffusivity B.start k ≤ 2*t := hδ.trans ?_
  · exact hpair.trans (by
      apply (div_le_div_iff₀ ht ht).2
      have hcoeff : 256*order d+576*diffusivity B.start k ≤ 256*order d+1152*t := by
        nlinarith [htiny]
      have hmul := mul_le_mul_of_nonneg_right hcoeff hδ0
      nlinarith [hpair',hmul])
  · unfold scale
    have he := Real.add_one_le_exp (-2*t)
    linarith

end Tangent
end SplitHeat
end Dual
end
end Landau.Sharp
