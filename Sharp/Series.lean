module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace Landau.Sharp

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
noncomputable section

/-- The binomial coefficients in the axial series, with g₀ = 1. -/
def axialG (β : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => axialG β k * (((k + 1 : ℕ) : ℝ) - β) / ((k + 2 : ℕ) : ℝ)

/-- cᵢ from Section 5, indexed by k=i-1 so the series begins at k=0. -/
def axialC (β : ℝ) (k : ℕ) : ℝ :=
  ((1 + β) * (2 + β) * axialG β k) /
    (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ))

/-- The two tails after retaining terms i=1,...,96. -/
def axialTail (β s : ℝ) : ℝ :=
  ∑' k : ℕ, axialC β (k + 96) * s ^ (k + 97)

def axialTailDeriv (β s : ℝ) : ℝ :=
  ∑' k : ℕ, (((k + 97 : ℕ) : ℝ) * axialC β (k + 96)) * s ^ (k + 96)

lemma axialG_bounds (β : ℝ) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 3) :
    ∀ k, 0 ≤ axialG β k ∧ axialG β k ≤ 1 := by
  intro k
  induction k with
  | zero => simp [axialG]
  | succ k ih =>
      have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      have hnum : 0 ≤ ((k + 1 : ℕ) : ℝ) - β := by linarith
      have hfac0 : 0 ≤ (((k + 1 : ℕ) : ℝ) - β) / ((k + 2 : ℕ) : ℝ) :=
        div_nonneg hnum (by positivity)
      have hfac1 : (((k + 1 : ℕ) : ℝ) - β) / ((k + 2 : ℕ) : ℝ) ≤ 1 := by
        have hd : 0 < ((k + 2 : ℕ) : ℝ) := by positivity
        rw [div_le_iff₀ hd]
        have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        nlinarith [hβ0]
      constructor
      · simp only [axialG]
        exact div_nonneg (mul_nonneg ih.1 hnum) (by positivity)
      · have hmul : axialG β k *
            ((((k + 1 : ℕ) : ℝ) - β) / ((k + 2 : ℕ) : ℝ)) ≤ axialG β k :=
          by simpa only [mul_one] using mul_le_mul_of_nonneg_left hfac1 ih.1
        have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        calc
          axialG β (k + 1) = axialG β k * ((((k + 1 : ℕ) : ℝ) - β) /
              ((k + 2 : ℕ) : ℝ)) := by
                simp only [axialG]
                field_simp
          _ ≤ axialG β k := hmul
          _ ≤ 1 := ih.2

lemma axialC_bounds (β : ℝ) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 3) (k : ℕ) :
    0 ≤ axialC β k ∧ axialC β k ≤
      4 / ((((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ))) := by
  have hg := axialG_bounds β hβ0 hβ k
  have hf0 : 0 ≤ (1 + β) * (2 + β) := by positivity
  have hf4 : (1 + β) * (2 + β) ≤ 4 := by nlinarith
  have hd : 0 < (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) := by positivity
  constructor
  · unfold axialC
    exact div_nonneg (mul_nonneg hf0 hg.1) (le_of_lt hd)
  · unfold axialC
    rw [div_le_div_iff_of_pos_right hd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hg.2) hf0]

lemma axialC_tail_bound (β : ℝ) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 3) (k : ℕ) :
    axialC β (k + 96) ≤ 4 / 97 := by
  have hc := axialC_bounds β hβ0 hβ (k + 96)
  have hiNat : 97 ≤ k + 98 := by omega
  have hjNat : 1 ≤ k + 99 := by omega
  have hi : (97 : ℝ) ≤ ((k + 98 : ℕ) : ℝ) := by exact_mod_cast hiNat
  have hj : (1 : ℝ) ≤ ((k + 99 : ℕ) : ℝ) := by exact_mod_cast hjNat
  have hden : (97 : ℝ) ≤ (((k + 98 : ℕ) : ℝ) * ((k + 99 : ℕ) : ℝ)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hj)]
  have hfrac : 4 / ((((k + 98 : ℕ) : ℝ) * ((k + 99 : ℕ) : ℝ))) ≤ 4 / 97 := by
    exact div_le_div₀ (by norm_num : (0 : ℝ) ≤ 4) le_rfl
      (by norm_num : (0 : ℝ) < 97) hden
  exact hc.2.trans hfrac

lemma axialDerivCoeff_tail_bound (β : ℝ) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 3) (k : ℕ) :
    ((k + 97 : ℕ) : ℝ) * axialC β (k + 96) ≤ 4 / 97 := by
  have hc := axialC_bounds β hβ0 hβ (k + 96)
  have hi : 0 < ((k + 98 : ℕ) : ℝ) := by positivity
  have hj : 0 < ((k + 99 : ℕ) : ℝ) := by positivity
  have hbase : ((k + 97 : ℕ) : ℝ) *
      (4 / (((k + 98 : ℕ) : ℝ) * ((k + 99 : ℕ) : ℝ))) ≤ 4 / 97 := by
    have hnumNat : k + 97 ≤ k + 98 := by omega
    have h97Nat : 97 ≤ k + 97 := by omega
    have hnum : ((k + 97 : ℕ) : ℝ) ≤ ((k + 98 : ℕ) : ℝ) := by exact_mod_cast hnumNat
    have h97 : (97 : ℝ) ≤ ((k + 97 : ℕ) : ℝ) := by exact_mod_cast h97Nat
    have hprod : 0 < (((k + 98 : ℕ) : ℝ) * ((k + 99 : ℕ) : ℝ)) := mul_pos hi hj
    have hx : ((k + 98 : ℕ) : ℝ) = ((k + 97 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hy : ((k + 99 : ℕ) : ℝ) = ((k + 97 : ℕ) : ℝ) + 2 := by push_cast; ring
    rw [hx, hy]
    field_simp
    nlinarith
  calc
    ((k + 97 : ℕ) : ℝ) * axialC β (k + 96) ≤
        ((k + 97 : ℕ) : ℝ) *
          (4 / (((k + 98 : ℕ) : ℝ) * ((k + 99 : ℕ) : ℝ))) := by
            exact mul_le_mul_of_nonneg_left hc.2 (by positivity)
    _ ≤ 4 / 97 := hbase

lemma axial_geom_summable (s : ℝ) (hs0 : 0 ≤ s) (hs : s < 1) :
    Summable (fun k : ℕ => s ^ (k + 96)) := by
  have hgeom := summable_geometric_of_lt_one hs0 hs
  have hshift := hgeom.mul_right (s ^ 96)
  simpa [pow_add, mul_comm] using hshift

lemma axial_geom_tsum (s : ℝ) (hs0 : 0 ≤ s) (hs : s < 1) :
    ∑' k : ℕ, s ^ (k + 96) = s ^ 96 / (1 - s) := by
  have hgeom := tsum_geometric_of_lt_one hs0 hs
  calc
    ∑' k : ℕ, s ^ (k + 96) = ∑' k : ℕ, s ^ 96 * s ^ k := by
      congr 1
      funext k
      rw [pow_add]
      ring
    _ = s ^ 96 * ∑' k : ℕ, s ^ k := tsum_mul_left
    _ = s ^ 96 / (1 - s) := by rw [hgeom, div_eq_mul_inv]

lemma axial_tail_summable (β s : ℝ) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 3)
    (hs0 : 0 ≤ s) (hs : s ≤ 13 / 16) :
    Summable (fun k : ℕ => axialC β (k + 96) * s ^ (k + 97)) ∧
    Summable (fun k : ℕ => (((k + 97 : ℕ) : ℝ) * axialC β (k + 96)) * s ^ (k + 96)) := by
  have hg := axial_geom_summable s hs0 (by linarith : s < 1)
  have hmajor : Summable (fun k : ℕ => (4 / 97 : ℝ) * s ^ (k + 96)) :=
    Summable.mul_left _ hg
  constructor
  · apply Summable.of_nonneg_of_le (fun k => mul_nonneg (axialC_bounds β hβ0 hβ _).1 (pow_nonneg hs0 _))
    intro k
    have hc := axialC_tail_bound β hβ0 hβ k
    have hp : s ^ (k + 97) ≤ s ^ (k + 96) := by
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left (show s ≤ 1 by linarith) (pow_nonneg hs0 (k + 96))]
    exact mul_le_mul hc hp (pow_nonneg hs0 _) (by positivity)
    exact hmajor
  · apply Summable.of_nonneg_of_le (fun k => mul_nonneg (mul_nonneg (by positivity) (axialC_bounds β hβ0 hβ _).1) (pow_nonneg hs0 _))
    intro k
    exact mul_le_mul_of_nonneg_right (axialDerivCoeff_tail_bound β hβ0 hβ k) (pow_nonneg hs0 _)
    exact hmajor

/-- Both complete series (and hence their tails) are absolutely summable. -/
theorem axial_series_abs_summable (β s : ℝ) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 3)
    (hs0 : 0 ≤ s) (hs : s ≤ 13 / 16) :
    Summable (fun k : ℕ => axialC β k * s ^ (k + 1)) ∧
    Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) * axialC β k) * s ^ k) := by
  have htail := axial_tail_summable β s hβ0 hβ hs0 hs
  constructor
  · exact (summable_nat_add_iff (f := fun k : ℕ => axialC β k * s ^ (k + 1)) 96).1
      (by simpa [Nat.add_assoc] using htail.1)
  · exact (summable_nat_add_iff
      (f := fun k : ℕ => (((k + 1 : ℕ) : ℝ) * axialC β k) * s ^ k) 96).1
      (by simpa [Nat.add_assoc] using htail.2)

lemma axial_tail_pointwise {β s : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 3)
    (hs0 : 0 ≤ s) (hs : s ≤ 13 / 16) (k : ℕ) :
    0 ≤ axialC β (k + 96) * s ^ (k + 97) ∧
      axialC β (k + 96) * s ^ (k + 97) ≤ (4 / 97 : ℝ) * s ^ (k + 96) ∧
    0 ≤ (((k + 97 : ℕ) : ℝ) * axialC β (k + 96)) * s ^ (k + 96) ∧
      (((k + 97 : ℕ) : ℝ) * axialC β (k + 96)) * s ^ (k + 96) ≤
        (4 / 97 : ℝ) * s ^ (k + 96) := by
  have hc := axialC_tail_bound β hβ0 hβ k
  have hd := axialDerivCoeff_tail_bound β hβ0 hβ k
  have hp0 := pow_nonneg hs0 (k + 96)
  have hp1 : s ^ (k + 97) ≤ s ^ (k + 96) := by
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left (show s ≤ 1 by linarith) hp0]
  refine ⟨mul_nonneg (axialC_bounds β hβ0 hβ _).1 (pow_nonneg hs0 _), ?_,
    mul_nonneg (mul_nonneg (by positivity) (axialC_bounds β hβ0 hβ _).1) hp0, ?_⟩
  · calc
      axialC β (k + 96) * s ^ (k + 97) ≤ axialC β (k + 96) * s ^ (k + 96) :=
        mul_le_mul_of_nonneg_left hp1 (axialC_bounds β hβ0 hβ _).1
      _ ≤ (4 / 97 : ℝ) * s ^ (k + 96) := mul_le_mul_of_nonneg_right hc hp0
  · exact mul_le_mul_of_nonneg_right hd hp0

theorem axial_series_tails (β s : ℝ) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 3)
    (hs0 : 0 ≤ s) (hs : s ≤ 13 / 16) :
    0 ≤ axialTail β s ∧ axialTail β s ≤ 1 / (2 : ℝ) ^ 26 ∧
    0 ≤ axialTailDeriv β s ∧ axialTailDeriv β s ≤ 1 / (2 : ℝ) ^ 26 := by
  have hslt : s < 1 := by linarith
  have hsumm := axial_tail_summable β s hβ0 hβ hs0 hs
  have hmajorSumm := axial_geom_summable s hs0 hslt
  have hmajor := (Summable.mul_left (4 / 97 : ℝ) hmajorSumm)
  have hgeom := axial_geom_tsum s hs0 hslt
  have hbound : (4 / 97 : ℝ) * (s ^ 96 / (1 - s)) ≤
      (4 / 97 : ℝ) * ((13 / 16 : ℝ) ^ 96 / (1 - 13 / 16)) := by
    have hpow : s ^ 96 ≤ (13 / 16 : ℝ) ^ 96 := pow_le_pow_left₀ hs0 hs 96
    have hden : 0 < 1 - s := by linarith
    have hratio : s ^ 96 / (1 - s) ≤ (13 / 16 : ℝ) ^ 96 / (1 - 13 / 16) :=
      div_le_div₀ (by positivity : (0 : ℝ) ≤ (13 / 16 : ℝ) ^ 96)
        hpow (by norm_num) (by linarith)
    exact mul_le_mul_of_nonneg_left hratio (by norm_num)
  have hnum : (4 / 97 : ℝ) * ((13 / 16 : ℝ) ^ 96 / (1 - 13 / 16)) <
      1 / (2 : ℝ) ^ 26 := by norm_num
  have hgeomBound : (4 / 97 : ℝ) * (s ^ 96 / (1 - s)) ≤ 1 / (2 : ℝ) ^ 26 :=
    le_trans hbound hnum.le
  have hTnonneg : 0 ≤ axialTail β s := by
    unfold axialTail
    exact tsum_nonneg fun k => mul_nonneg (axialC_bounds β hβ0 hβ _).1 (pow_nonneg hs0 _)
  have hTle : axialTail β s ≤ 1 / (2 : ℝ) ^ 26 := by
    unfold axialTail
    calc
      ∑' k, axialC β (k + 96) * s ^ (k + 97) ≤
          ∑' k, (4 / 97 : ℝ) * s ^ (k + 96) :=
        hsumm.1.tsum_le_tsum (fun k => (axial_tail_pointwise hβ0 hβ hs0 hs k).2.1) hmajor
      _ = (4 / 97 : ℝ) * (s ^ 96 / (1 - s)) := by rw [← hgeom, tsum_mul_left]
      _ ≤ 1 / (2 : ℝ) ^ 26 := hgeomBound
  have hDnonneg : 0 ≤ axialTailDeriv β s := by
    unfold axialTailDeriv
    exact tsum_nonneg fun k => (axial_tail_pointwise hβ0 hβ hs0 hs k).2.2.1
  have hDle : axialTailDeriv β s ≤ 1 / (2 : ℝ) ^ 26 := by
    unfold axialTailDeriv
    calc
      ∑' k, (((k + 97 : ℕ) : ℝ) * axialC β (k + 96)) * s ^ (k + 96) ≤
          ∑' k, (4 / 97 : ℝ) * s ^ (k + 96) :=
        hsumm.2.tsum_le_tsum (fun k => (axial_tail_pointwise hβ0 hβ hs0 hs k).2.2.2) hmajor
      _ = (4 / 97 : ℝ) * (s ^ 96 / (1 - s)) := by rw [← hgeom, tsum_mul_left]
      _ ≤ 1 / (2 : ℝ) ^ 26 := hgeomBound
  exact ⟨hTnonneg, hTle, hDnonneg, hDle⟩

#print axioms axial_series_tails
#print axioms axial_series_abs_summable

end
end Landau.Sharp
