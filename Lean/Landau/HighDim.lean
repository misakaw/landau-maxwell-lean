module

public import Landau.Pair
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace Landau.High

noncomputable section

set_option maxHeartbeats 2500000

def qDim (d : ℕ) : ℝ := (d : ℝ) - 1

def angularCoeff (d : ℕ) : ℝ :=
  let q := qDim d
  (4 * q - 1) / (2 * (q + 2) ^ 2)

def xSquareSum {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (x i) ^ 2

def normalizedDefect {d : ℕ} (x : Fin d → ℝ) (J : ℝ) : ℝ :=
  J + ∑ i : Fin d, x i

def defectBudget {d : ℕ} (J : ℝ) (x : Fin d → ℝ) : ℝ :=
  (5 / 256 : ℝ) * xSquareSum x + (angularCoeff d / 8) * J ^ 2

def hotSet {d : ℕ} (M : Fin d → ℝ) : Finset (Fin d) :=
  Finset.univ.filter fun i => M i < 1

def coldSet {d : ℕ} (M : Fin d → ℝ) : Finset (Fin d) :=
  (hotSet M)ᶜ

def hotMass {d : ℕ} (M : Fin d → ℝ) : ℝ :=
  ∑ i ∈ hotSet M, (1 - M i)

def highX {d : ℕ} (M I : Fin d → ℝ) (U : ℝ) : ℝ :=
  let rho := U / (1 - U)
  if 0 < U then Real.sqrt (∑ i ∈ hotSet M, (M i * I i - 1) ^ 2) / rho else 0

def highY {d : ℕ} (M I : Fin d → ℝ) (U : ℝ) : ℝ :=
  let rho := U / (1 - U)
  if 0 < U then Real.sqrt (∑ i ∈ coldSet M, (M i * I i - 1) ^ 2) / rho else 0

def highW {d : ℕ} (M I : Fin d → ℝ) (U : ℝ) : ℝ :=
  Real.sqrt (highX M I U ^ 2 + highY M I U ^ 2)

def highCoordinateX {d : ℕ} (M I : Fin d → ℝ) (i : Fin d) : ℝ :=
  M i * I i - 1

def highCoordinateA {d : ℕ} (M I : Fin d → ℝ) (i : Fin d) : ℝ :=
  M i * I i

def highCoordinateZ {d : ℕ} (M I : Fin d → ℝ) (i : Fin d) : ℝ :=
  (1 - M i) / M i * (M i * I i)

def highAnisotropy {d : ℕ} (M : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (1 - M i) ^ 2 / M i

def highRemainder {d : ℕ} (M : Fin d → ℝ) : ℝ :=
  ((d : ℝ) * highAnisotropy M) ^ 2 /
    (56 * (qDim d) ^ 2 * angularCoeff d)

def highPair {d : ℕ} (M : Fin d → ℝ) (i j : Fin d) : ℝ :=
  Landau.Coordinate.price (M i) (M j)

def highPairRow {d : ℕ} (M : Fin d → ℝ) (i : Fin d) : ℝ :=
  ∑ j : Fin d, highPair M i j

def highZ {d : ℕ} (M I : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, highCoordinateZ M I i

def highPairTotal {d : ℕ} (M I : Fin d → ℝ) : ℝ :=
  Landau.Coordinate.pricedRows M I

def highDefect {d : ℕ} (M I : Fin d → ℝ) (J : ℝ) : ℝ :=
  normalizedDefect (highCoordinateX M I) J

lemma qDim_ge_two {d : ℕ} (hd : 3 ≤ d) : 2 ≤ qDim d := by
  have hdreal : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  dsimp [qDim]
  linarith

lemma qDim_pos {d : ℕ} (hd : 3 ≤ d) : 0 < qDim d := by
  have h := qDim_ge_two hd
  dsimp [qDim] at h ⊢
  linarith

lemma angularCoeff_pos {d : ℕ} (hd : 3 ≤ d) : 0 < angularCoeff d := by
  have hq := qDim_ge_two hd
  rw [angularCoeff]
  have hq' : 0 < qDim d + 2 := by linarith
  have hn : 0 < 4 * qDim d - 1 := by linarith
  positivity

lemma dim_div_q_le_three_halves {d : ℕ} (hd : 3 ≤ d) :
    (d : ℝ) / qDim d ≤ (3 : ℝ) / 2 := by
  have hq := qDim_pos hd
  have hd' : 3 ≤ (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hq]
  dsimp [qDim]
  nlinarith

lemma angular_constant_dominates {d : ℕ} (hd : 3 ≤ d) :
    (5 : ℝ) ≤ 8 * (d : ℝ) * angularCoeff d := by
  have hq := qDim_ge_two hd
  have hpoly : 0 ≤ qDim d * (qDim d - 2) :=
    mul_nonneg (by linarith) (by linarith)
  have hd' : (d : ℝ) = qDim d + 1 := by dsimp [qDim]; ring
  have hkform : angularCoeff d =
      (4 * qDim d - 1) / (2 * (qDim d + 2) ^ 2) := by
    simp [angularCoeff]
  have hden : 0 < 2 * (qDim d + 2) ^ 2 := by positivity
  rw [hkform, hd']
  have heq : 8 * (qDim d + 1) * ((4 * qDim d - 1) /
      (2 * (qDim d + 2) ^ 2)) =
      (8 * (qDim d + 1) * (4 * qDim d - 1)) /
        (2 * (qDim d + 2) ^ 2) := by
    field_simp
  rw [heq, le_div_iff₀ hden]
  nlinarith [hpoly]

lemma quadratic_closure_bound {d : ℕ} (hd : 3 ≤ d)
    (x : Fin d → ℝ) (J : ℝ) :
    (normalizedDefect x J) ^ 2 ≤
      64 * (d : ℝ) * defectBudget J x := by
  have hdpos : 0 < (d : ℝ) := by
    have h := qDim_ge_two hd
    dsimp [qDim] at h
    exact_mod_cast (by omega : 0 < d)
  have hkpos : 0 < angularCoeff d := angularCoeff_pos hd
  have hkdom : (5 : ℝ) ≤ 8 * (d : ℝ) * angularCoeff d :=
    angular_constant_dominates hd
  let s : ℝ := ∑ i : Fin d, x i
  have hcs : s ^ 2 ≤ (d : ℝ) * xSquareSum x := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (fun _ : Fin d => (1 : ℝ))
    simpa [s, xSquareSum, mul_comm] using h
  have htwo : (s + J) ^ 2 ≤ (5 / 4 : ℝ) * s ^ 2 +
      (8 * (d : ℝ) * angularCoeff d) * J ^ 2 := by
    have hsquare : 0 ≤ (s - 4 * J) ^ 2 := sq_nonneg _
    nlinarith [hsquare, hkdom, sq_nonneg J]
  rw [normalizedDefect, defectBudget]
  dsimp [s] at *
  nlinarith [hcs, htwo, hkpos]

lemma terminal_quadratic_estimate (X Y : ℝ)
    (_hX : 0 ≤ X) (hY : (9 : ℝ) / 2 ≤ Y ^ 2) :
    -(15 : ℝ) / 8 * (X ^ 2 + Y ^ 2) + 6 * X + 27 / 8 + Y ^ 2 / 21 ≤
      -(27 : ℝ) / 560 := by
  have hx : -(15 : ℝ) / 8 * X ^ 2 + 6 * X ≤ 24 / 5 := by
    have hsquare : 0 ≤ (X - 8 / 5 : ℝ) ^ 2 := sq_nonneg _
    nlinarith [hsquare]
  have hy : (-(15 : ℝ) / 8 + (1 : ℝ) / 21) * Y ^ 2 ≤
      (-(15 : ℝ) / 8 + (1 : ℝ) / 21) * (9 / 2 : ℝ) := by
    have hc : -(15 : ℝ) / 8 + (1 : ℝ) / 21 < 0 := by norm_num
    exact mul_le_mul_of_nonpos_left hY (le_of_lt hc)
  norm_num at hx hy ⊢
  nlinarith [hx, hy]

lemma finite_jensen_cold {ι : Type*} (s : Finset ι) (δ : ι → ℝ)
    (q U : ℝ) (hq : 0 < q) (hcard : (s.card : ℝ) ≤ q)
    (hδ : ∀ i ∈ s, 0 ≤ δ i) (hδq : ∀ i ∈ s, q * δ i < 1)
    (hU : (∑ i ∈ s, δ i) = U) (hUpos : 0 < U) (hUlt : U < 1) :
    U / (1 - U) ≤ ∑ i ∈ s, δ i / (1 - q * δ i) := by
  classical
  let sPos := s.filter fun i => 0 < δ i
  have hPosSub : sPos ⊆ s := Finset.filter_subset _ _
  have hSumPos : (∑ i ∈ sPos, δ i) = U := by
    rw [Finset.sum_filter]
    rw [← hU]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hp : 0 < δ i
    · simp [hp]
    · have hz : δ i = 0 := le_antisymm (not_lt.mp hp) (hδ i hi)
      simp [hz]
  have hPosNonempty : sPos.Nonempty := by
    by_contra hn
    have he : sPos = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [he] at hSumPos
    simp at hSumPos
    linarith
  have hcardPos : (sPos.card : ℝ) ≤ q := by
    have hc := Finset.card_le_card hPosSub
    exact (Nat.cast_le.mpr hc).trans hcard
  let sqs : ℝ := ∑ i ∈ sPos, δ i ^ 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq sPos δ (fun _ => (1 : ℝ))
  have hcs' : U ^ 2 ≤ (sPos.card : ℝ) * sqs := by
    simpa [sqs, hSumPos, mul_comm] using hcs
  have hsqs : 0 ≤ sqs := by
    dsimp [sqs]
    exact Finset.sum_nonneg fun i _ => sq_nonneg (δ i)
  have hsqLower : U ^ 2 / q ≤ sqs := by
    apply (div_le_iff₀ hq).2
    have hprod := mul_le_mul_of_nonneg_right hcardPos hsqs
    nlinarith [hcs', hprod]
  let G : ℝ := ∑ i ∈ sPos, δ i * (1 - q * δ i)
  have hGpos : 0 < G := by
    dsimp [G]
    apply Finset.sum_pos
    intro i hi
    have hi' := Finset.mem_filter.mp hi
    have hδpos : 0 < δ i := hi'.2
    have hδq' : q * δ i < 1 := hδq i (hPosSub hi)
    exact mul_pos hδpos (by linarith)
    exact hPosNonempty
  have hGid : G = U - q * sqs := by
    calc
      G = ∑ i ∈ sPos, (δ i - q * δ i ^ 2) := by
        simp only [G]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = (∑ i ∈ sPos, δ i) - q * (∑ i ∈ sPos, δ i ^ 2) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = U - q * sqs := by
        rw [hSumPos]
  have hGle : G ≤ U * (1 - U) := by
    rw [hGid]
    nlinarith [hsqLower, hUpos, hUlt]
  have hgpos : ∀ i ∈ sPos, 0 < δ i * (1 - q * δ i) := by
    intro i hi
    have hi' := Finset.mem_filter.mp hi
    have hδpos : 0 < δ i := hi'.2
    have hδq' : q * δ i < 1 := hδq i (hPosSub hi)
    exact mul_pos hδpos (by linarith)
  have htitu := Finset.sq_sum_div_le_sum_sq_div sPos δ hgpos
  have hTitu' : U ^ 2 / G ≤ ∑ i ∈ sPos, δ i / (1 - q * δ i) := by
    calc
      U ^ 2 / G = (∑ i ∈ sPos, δ i) ^ 2 /
          ∑ i ∈ sPos, δ i * (1 - q * δ i) := by
            change U ^ 2 / (∑ i ∈ sPos, δ i * (1 - q * δ i)) = _
            rw [← hSumPos]
      _ ≤ ∑ i ∈ sPos, δ i ^ 2 / (δ i * (1 - q * δ i)) := htitu
      _ = ∑ i ∈ sPos, δ i / (1 - q * δ i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_filter.mp hi
        have hdi : δ i ≠ 0 := ne_of_gt hi'.2
        have hden : 1 - q * δ i ≠ 0 := ne_of_gt (by linarith [hδq i (hPosSub hi)])
        field_simp [hdi, hden]
  have hWhole : (∑ i ∈ sPos, δ i / (1 - q * δ i)) =
      ∑ i ∈ s, δ i / (1 - q * δ i) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hp : 0 < δ i
    · simp [hp]
    · have hz : δ i = 0 := le_antisymm (not_lt.mp hp) (hδ i hi)
      simp [hz]
  have hCompare : U / (1 - U) ≤ U ^ 2 / G := by
    have hden : 0 < U * (1 - U) := mul_pos hUpos (by linarith)
    rw [show U / (1 - U) = U ^ 2 / (U * (1 - U)) by
      field_simp [ne_of_gt hUpos, ne_of_gt (by linarith : 0 < 1 - U)]
      ]
    exact div_le_div_of_nonneg_left (sq_nonneg U) hGpos hGle
  exact hCompare.trans (hTitu'.trans_eq hWhole)

lemma cold_deviation_sum_eq_hotMass {d : ℕ} (M : Fin d → ℝ)
    (hMsum : (∑ i : Fin d, M i) = (d : ℝ)) :
    (∑ i ∈ coldSet M, (M i - 1)) = hotMass M := by
  have htotal : (∑ i : Fin d, (1 - M i)) = 0 := by
    simp [Finset.sum_sub_distrib, hMsum]
  have hcompl : (∑ i ∈ (hotSet M)ᶜ, (1 - M i)) =
      -∑ i ∈ (hotSet M)ᶜ, (M i - 1) := by
    calc
      (∑ i ∈ (hotSet M)ᶜ, (1 - M i)) =
          ∑ i ∈ (hotSet M)ᶜ, -(M i - 1) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hnot : ¬ M i < 1 := by
              simpa [hotSet] using (Finset.mem_compl.mp hi)
            have hle : 1 ≤ M i := le_of_not_gt hnot
            ring
      _ = -∑ i ∈ (hotSet M)ᶜ, (M i - 1) := by rw [Finset.sum_neg_distrib]
  have hsplit := Finset.sum_add_sum_compl (hotSet M) (fun i => 1 - M i)
  have hsplit0 : hotMass M +
      (∑ i ∈ (hotSet M)ᶜ, (1 - M i)) = 0 := by
    unfold hotMass
    rw [hsplit, htotal]
  rw [hcompl] at hsplit0
  change (∑ i ∈ (hotSet M)ᶜ, (M i - 1)) = hotMass M
  linarith

lemma hotMass_nonneg {d : ℕ} (M : Fin d → ℝ) : 0 ≤ hotMass M := by
  unfold hotMass
  exact Finset.sum_nonneg fun i hi => by
    have hm : M i < 1 := (Finset.mem_filter.mp hi).2
    linarith

lemma hot_nonempty_of_hotMass_pos {d : ℕ} (M : Fin d → ℝ)
    (hU : 0 < hotMass M) : (hotSet M).Nonempty := by
  classical
  by_contra hn
  have he : hotSet M = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  simp [hotMass, he] at hU

lemma cold_card_le_of_hot_nonempty {d : ℕ} (M : Fin d → ℝ)
    (hH : (hotSet M).Nonempty) : (coldSet M).card ≤ d - 1 := by
  have hcard : (coldSet M).card = (Finset.univ : Finset (Fin d)).card - (hotSet M).card := by
    change (Finset.univ \ hotSet M).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  have hHcard : 1 ≤ (hotSet M).card := Finset.one_le_card.mpr hH
  have huniv : (Finset.univ : Finset (Fin d)).card = d := by simp
  omega

lemma hotMass_lt_one {d : ℕ} (hd : 3 ≤ d) (M T : Fin d → ℝ)
    (_hMpos : ∀ i, 0 < M i) (hMsum : (∑ i : Fin d, M i) = (d : ℝ))
    (hTpos : ∀ i, 0 < T i)
    (hTemp : ∀ i, T i = (d : ℝ) - qDim d * M i) :
    hotMass M < 1 := by
  let U := hotMass M
  change U < 1
  have hUpos_or_zero : U = 0 ∨ 0 < U := by
    have hU0 : 0 ≤ U := hotMass_nonneg M
    rcases hU0.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  rcases hUpos_or_zero with hzero | hUpos
  · simp [U, hzero]
  · have hH : (hotSet M).Nonempty := hot_nonempty_of_hotMass_pos M (by simpa [U] using hUpos)
    have hC : (coldSet M).Nonempty := by
      by_contra hn
      have he : coldSet M = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      have hsum := cold_deviation_sum_eq_hotMass M hMsum
      simp [he] at hsum
      linarith [hUpos]
    have hcardN := cold_card_le_of_hot_nonempty M hH
    have hq : 0 < qDim d := qDim_pos hd
    have hcardR : ((coldSet M).card : ℝ) ≤ qDim d := by
      have hnat : (coldSet M).card ≤ d - 1 := hcardN
      have hcast : ((coldSet M).card : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hqeq : ((d - 1 : ℕ) : ℝ) = qDim d := by
        simp [qDim, Nat.cast_sub (by omega : 1 ≤ d)]
      rw [hqeq] at hcast
      exact hcast
    have hdelta : ∀ i ∈ coldSet M, 0 ≤ M i - 1 := by
      intro i hi
      have hnot : ¬ M i < 1 := by
        simpa [hotSet, coldSet] using hi
      linarith [le_of_not_gt hnot]
    have hdeltaLt : ∀ i ∈ coldSet M, M i - 1 < 1 / qDim d := by
      intro i hi
      have htemp := hTpos i
      rw [hTemp i] at htemp
      have hqm : qDim d * M i < (d : ℝ) := by linarith
      have hdq : (d : ℝ) = qDim d + 1 := by dsimp [qDim]; ring
      have hqd : qDim d * (M i - 1) < 1 := by nlinarith [hqm, hdq]
      exact (lt_div_iff₀ hq).2 (by nlinarith [hqd])
    have hsumlt :
        (∑ i ∈ coldSet M, (M i - 1)) <
          (coldSet M).card * (1 / qDim d) := by
      have h := Finset.sum_lt_sum_of_nonempty hC hdeltaLt
      simpa using h
    have hsumEq := cold_deviation_sum_eq_hotMass M hMsum
    have hcardDiv : (coldSet M).card * (1 / qDim d) ≤ 1 := by
      calc
        (coldSet M).card * (1 / qDim d) ≤ qDim d * (1 / qDim d) :=
          mul_le_mul_of_nonneg_right hcardR (by positivity)
        _ = 1 := by field_simp [ne_of_gt hq]
    linarith [hsumlt, hsumEq, hcardDiv]

lemma row_le_half_total {d : ℕ} (r : Fin d → Fin d → ℝ)
    (hsymm : ∀ i j, r i j = r j i)
    (hdiag : ∀ i, r i i = 0)
    (hnonneg : ∀ i j, 0 ≤ r i j) (i : Fin d) :
    (∑ j : Fin d, r i j) ≤ (∑ k : Fin d, ∑ l : Fin d, r k l) / 2 := by
  classical
  let cut (k l : Fin d) :=
    (if k = i then r k l else 0) + (if l = i then r k l else 0)
  have hcut : ∀ k l, cut k l ≤ r k l := by
    intro k l
    by_cases hk : k = i <;> by_cases hl : l = i
    · subst k
      subst l
      simp [cut, hdiag]
    · subst k
      simp [cut, hl]
    · subst l
      simp [cut, hk]
    · simp [cut, hk, hl, hnonneg]
  have hsumcut : (∑ k : Fin d, ∑ l : Fin d, cut k l) =
      2 * (∑ j : Fin d, r i j) := by
    simp [cut, Finset.sum_add_distrib, Finset.sum_ite_eq', hsymm]
    ring
  have hsumle : (∑ k : Fin d, ∑ l : Fin d, cut k l) ≤
      ∑ k : Fin d, ∑ l : Fin d, r k l := by
    apply Finset.sum_le_sum
    intro k hk
    apply Finset.sum_le_sum
    intro l hl
    exact hcut k l
  rw [hsumcut] at hsumle
  linarith

lemma row_square_sum_bound {d : ℕ} (r : Fin d → Fin d → ℝ) (D : ℝ)
    (hsymm : ∀ i j, r i j = r j i)
    (hdiag : ∀ i, r i i = 0)
    (hnonneg : ∀ i j, 0 ≤ r i j)
    (htotal : (∑ i : Fin d, ∑ j : Fin d, r i j) = 2 * D) :
    (∑ i : Fin d, (∑ j : Fin d, r i j) ^ 2) ≤ 2 * D ^ 2 := by
  have hrow (i : Fin d) : (∑ j : Fin d, r i j) ≤ D := by
    calc
      (∑ j : Fin d, r i j) ≤ (∑ k : Fin d, ∑ l : Fin d, r k l) / 2 :=
        row_le_half_total r hsymm hdiag hnonneg i
      _ = D := by rw [htotal]; ring
  have hrowPos (i : Fin d) : 0 ≤ ∑ j : Fin d, r i j :=
    Finset.sum_nonneg fun j _ => hnonneg i j
  have hterm (i : Fin d) : (∑ j : Fin d, r i j) ^ 2 ≤
      D * (∑ j : Fin d, r i j) := by
    nlinarith [hrow i, hrowPos i]
  have hsumrows : (∑ i : Fin d, ∑ j : Fin d, r i j) = 2 * D := htotal
  calc
    (∑ i : Fin d, (∑ j : Fin d, r i j) ^ 2) ≤
        ∑ i : Fin d, D * (∑ j : Fin d, r i j) :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = D * (∑ i : Fin d, ∑ j : Fin d, r i j) := by rw [Finset.mul_sum]
    _ = 2 * D ^ 2 := by rw [hsumrows]; ring

lemma le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hn
  have hba : b < a := lt_of_not_ge hn
  have hsum : 0 < a + b := by linarith
  have hprod : 0 < (a - b) * (a + b) := mul_pos (by linarith) hsum
  nlinarith [hprod]

lemma pair_scalar_bound (U rho y W : ℝ)
    (hU : 0 ≤ U) (hU1 : U < 1)
    (_hrho : rho = U / (1 - U)) (hy : y = 2 * U / (1 + U))
    (_hW : 0 ≤ W) :
    4 * (1 - y) + Real.sqrt 2 * y * W ≤ 4 + W ^ 2 / 8 := by
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hy1 : y ≤ 1 := by
    rw [hy]
    apply (div_le_iff₀ (by linarith [hU])).2
    nlinarith [hU1]
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  by_cases hcase : Real.sqrt 2 * W ≤ 4
  · nlinarith [hcase, hy0]
  · have hlinear : 4 * (1 - y) + Real.sqrt 2 * y * W ≤ Real.sqrt 2 * W := by
      nlinarith [hy0, hy1, hcase]
    have hparab : Real.sqrt 2 * W ≤ 4 + W ^ 2 / 8 := by
      have hs := sq_nonneg (W - 4 * Real.sqrt 2)
      nlinarith [hs, hs2]
    linarith

lemma anisotropy_hot_cold_bound {d : ℕ} (M : Fin d → ℝ)
    (_hMpos : ∀ i, 0 < M i) (hMsum : (∑ i : Fin d, M i) = (d : ℝ))
    (hU : hotMass M < 1) :
    highAnisotropy M ≤ hotMass M ^ 2 / (1 - hotMass M) +
      hotMass M ^ 2 / (1 + hotMass M) := by
  classical
  let U := hotMass M
  have hU0 : 0 ≤ U := hotMass_nonneg M
  have hsumδ : (∑ i ∈ coldSet M, (M i - 1)) = U :=
    cold_deviation_sum_eq_hotMass M hMsum
  have hsplit := Finset.sum_add_sum_compl (hotSet M)
    (fun i => (1 - M i) ^ 2 / M i)
  have hhotRewrite : (∑ i ∈ hotSet M, (1 - M i) ^ 2 / M i) =
      ∑ i ∈ hotSet M, (1 - M i) ^ 2 / (1 - (1 - M i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hcoldRewrite : (∑ i ∈ coldSet M, (1 - M i) ^ 2 / M i) =
      ∑ i ∈ coldSet M, (M i - 1) ^ 2 / (1 + (M i - 1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hhotUpper : (∑ i ∈ hotSet M, (1 - M i) ^ 2 / (1 - (1 - M i))) ≤
      U ^ 2 / (1 - U) := by
    calc
      (∑ i ∈ hotSet M, (1 - M i) ^ 2 / (1 - (1 - M i))) ≤
          ∑ i ∈ hotSet M, ((1 - M i) * U / (1 - U)) := by
        apply Finset.sum_le_sum
        intro i hi
        let h := 1 - M i
        have hnonneg : 0 ≤ h := by
          have := (Finset.mem_filter.mp hi).2
          dsimp [h]
          linarith
        have hle : h ≤ U := by
          have hs := Finset.single_le_sum
            (f := fun j => 1 - M j)
            (fun j hj => by
              have hj' := (Finset.mem_filter.mp hj).2
              linarith)
            hi
          simpa [hotMass, U, h] using hs
        have hden : 0 < 1 - h := by
          dsimp [h]
          linarith
        have hUden : 0 < 1 - U := by dsimp [U] at hU ⊢; linarith
        have hratio : h / (1 - h) ≤ U / (1 - U) := by
          apply (div_le_div_iff₀ hden hUden).2
          nlinarith [hle]
        have hmul := mul_le_mul_of_nonneg_left hratio hnonneg
        have hleft : h ^ 2 / (1 - h) = h * (h / (1 - h)) := by
          field_simp [ne_of_gt hden]
        have hright : h * (U / (1 - U)) = h * U / (1 - U) := by ring
        calc
          (1 - M i) ^ 2 / (1 - (1 - M i)) = h ^ 2 / (1 - h) := by rfl
          _ = h * (h / (1 - h)) := hleft
          _ ≤ h * (U / (1 - U)) := hmul
          _ = h * U / (1 - U) := hright
      _ = U ^ 2 / (1 - U) := by
        calc
          (∑ i ∈ hotSet M, (1 - M i) * U / (1 - U)) =
              (∑ i ∈ hotSet M, (1 - M i) * (U / (1 - U))) := by
                apply Finset.sum_congr rfl
                intro i hi
                ring
          _ = (∑ i ∈ hotSet M, (1 - M i)) * (U / (1 - U)) := by
                rw [Finset.sum_mul]
          _ = U ^ 2 / (1 - U) := by simp [U, hotMass]; ring
  have hcoldUpper : (∑ i ∈ coldSet M, (M i - 1) ^ 2 / (1 + (M i - 1))) ≤
      U ^ 2 / (1 + U) := by
    calc
      (∑ i ∈ coldSet M, (M i - 1) ^ 2 / (1 + (M i - 1))) ≤
          ∑ i ∈ coldSet M, ((M i - 1) * U / (1 + U)) := by
        apply Finset.sum_le_sum
        intro i hi
        let δ := M i - 1
        have hδnonneg : 0 ≤ δ := by
          have hnot : ¬ M i < 1 := by
            simpa [hotSet, coldSet] using hi
          dsimp [δ]
          linarith [le_of_not_gt hnot]
        have hδle : δ ≤ U := by
          have hsum := hsumδ
          have hsingle := Finset.single_le_sum
            (f := fun j => M j - 1)
            (fun j hj => by
              have hnot : ¬ M j < 1 := by simpa [hotSet, coldSet] using hj
              linarith [le_of_not_gt hnot]) hi
          dsimp [δ]
          linarith [hsum]
        have hden : 0 < 1 + δ := by linarith
        have hUden : 0 < 1 + U := by linarith [hU0]
        have hratio : δ / (1 + δ) ≤ U / (1 + U) := by
          apply (div_le_div_iff₀ hden hUden).2
          nlinarith [hδle]
        have hmul := mul_le_mul_of_nonneg_left hratio hδnonneg
        have hleft : δ ^ 2 / (1 + δ) = δ * (δ / (1 + δ)) := by
          field_simp [ne_of_gt hden]
        have hright : δ * (U / (1 + U)) = δ * U / (1 + U) := by ring
        calc
          (M i - 1) ^ 2 / (1 + (M i - 1)) = δ ^ 2 / (1 + δ) := by rfl
          _ = δ * (δ / (1 + δ)) := hleft
          _ ≤ δ * (U / (1 + U)) := hmul
          _ = δ * U / (1 + U) := hright
      _ = U ^ 2 / (1 + U) := by
        calc
          (∑ i ∈ coldSet M, (M i - 1) * U / (1 + U)) =
              (∑ i ∈ coldSet M, (M i - 1) * (U / (1 + U))) := by
                apply Finset.sum_congr rfl
                intro i hi
                ring
          _ = (∑ i ∈ coldSet M, (M i - 1)) * (U / (1 + U)) := by
                rw [Finset.sum_mul]
          _ = U ^ 2 / (1 + U) := by rw [hsumδ]; ring
  have hSsplit : highAnisotropy M =
      (∑ i ∈ hotSet M, (1 - M i) ^ 2 / M i) +
      (∑ i ∈ coldSet M, (1 - M i) ^ 2 / M i) := by
    unfold highAnisotropy
    simpa [coldSet] using hsplit.symm
  rw [hSsplit, hhotRewrite, hcoldRewrite]
  exact add_le_add hhotUpper hcoldUpper

lemma highX_sq_formula {d : ℕ} (M I : Fin d → ℝ) (U : ℝ)
    (hU : 0 < U) (hUlt : U < 1) :
    (U / (1 - U)) ^ 2 * highX M I U ^ 2 =
      ∑ i ∈ hotSet M, (highCoordinateX M I i) ^ 2 := by
  have hs : 0 ≤ ∑ i ∈ hotSet M, (highCoordinateX M I i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hs' : 0 ≤ ∑ i ∈ hotSet M, (M i * I i - 1) ^ 2 := hs
  have hrho : 0 < U / (1 - U) := div_pos hU (by linarith)
  simp only [highCoordinateX, highX, ite_eq_left hU]
  field_simp [ne_of_gt hrho]
  rw [Real.sq_sqrt hs']

lemma highY_sq_formula {d : ℕ} (M I : Fin d → ℝ) (U : ℝ)
    (hU : 0 < U) (hUlt : U < 1) :
    (U / (1 - U)) ^ 2 * highY M I U ^ 2 =
      ∑ i ∈ coldSet M, (highCoordinateX M I i) ^ 2 := by
  have hs : 0 ≤ ∑ i ∈ coldSet M, (highCoordinateX M I i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hs' : 0 ≤ ∑ i ∈ coldSet M, (M i * I i - 1) ^ 2 := hs
  have hrho : 0 < U / (1 - U) := div_pos hU (by linarith)
  simp only [highCoordinateX, highY, ite_eq_left hU]
  field_simp [ne_of_gt hrho]
  rw [Real.sq_sqrt hs']

lemma highX_scale_formula {d : ℕ} (M I : Fin d → ℝ) (U : ℝ)
    (hU : 0 < U) (hUlt : U < 1) :
    (U / (1 - U)) * highX M I U =
      Real.sqrt (∑ i ∈ hotSet M, (highCoordinateX M I i) ^ 2) := by
  have hrho : 0 < U / (1 - U) := div_pos hU (by linarith)
  simp only [highCoordinateX, highX, ite_eq_left hU]
  field_simp [ne_of_gt hrho]

lemma highY_scale_formula {d : ℕ} (M I : Fin d → ℝ) (U : ℝ)
    (hU : 0 < U) (hUlt : U < 1) :
    (U / (1 - U)) * highY M I U =
      Real.sqrt (∑ i ∈ coldSet M, (highCoordinateX M I i) ^ 2) := by
  have hrho : 0 < U / (1 - U) := div_pos hU (by linarith)
  simp only [highCoordinateX, highY, ite_eq_left hU]
  field_simp [ne_of_gt hrho]

lemma cold_jensen_actual {d : ℕ} (hd : 3 ≤ d) (M T : Fin d → ℝ)
    (hTpos : ∀ i, 0 < T i)
    (hTemp : ∀ i, T i = (d : ℝ) - qDim d * M i)
    (hMsum : (∑ i : Fin d, M i) = (d : ℝ))
    (hUpos : 0 < hotMass M) (hUlt : hotMass M < 1) :
    hotMass M / (1 - hotMass M) ≤
      ∑ i ∈ coldSet M, (M i - 1) / T i := by
  have hq : 0 < qDim d := qDim_pos hd
  have hH : (hotSet M).Nonempty := hot_nonempty_of_hotMass_pos M hUpos
  have hC : (coldSet M).Nonempty := by
    by_contra hn
    have he : coldSet M = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hsum := cold_deviation_sum_eq_hotMass M hMsum
    rw [he] at hsum
    simp at hsum
    linarith
  have hcardN := cold_card_le_of_hot_nonempty M hH
  have hcard : ((coldSet M).card : ℝ) ≤ qDim d := by
    have hn : (coldSet M).card ≤ d - 1 := hcardN
    have hc : ((coldSet M).card : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hn
    have hqeq : ((d - 1 : ℕ) : ℝ) = qDim d := by
      simp [qDim, Nat.cast_sub (by omega : 1 ≤ d)]
    rw [hqeq] at hc
    exact hc
  have hdelta : ∀ i ∈ coldSet M, 0 ≤ M i - 1 := by
    intro i hi
    have hnot : ¬ M i < 1 := by simpa [coldSet, hotSet] using hi
    linarith [le_of_not_gt hnot]
  have hdeltaq : ∀ i ∈ coldSet M, qDim d * (M i - 1) < 1 := by
    intro i hi
    have htemp := hTpos i
    rw [hTemp i] at htemp
    have hqm : qDim d * M i < (d : ℝ) := by linarith
    have hdq : (d : ℝ) = qDim d + 1 := by dsimp [qDim]; ring
    nlinarith [hqm, hdq]
  have hsum := cold_deviation_sum_eq_hotMass M hMsum
  have hj := finite_jensen_cold (coldSet M) (fun i => M i - 1) (qDim d)
      (hotMass M) hq hcard hdelta hdeltaq hsum hUpos hUlt
  calc
    hotMass M / (1 - hotMass M) ≤
        ∑ i ∈ coldSet M, (M i - 1) / (1 - qDim d * (M i - 1)) := hj
    _ = ∑ i ∈ coldSet M, (M i - 1) / T i := by
      apply Finset.sum_congr rfl
      intro i hi
      have htemp' : T i = 1 - qDim d * (M i - 1) := by
        rw [hTemp i]
        dsimp [qDim]
        ring
      rw [htemp']

lemma hotcold_cancellation_bounds {d : ℕ} (hd : 3 ≤ d)
    (M T I : Fin d → ℝ)
    (hMpos : ∀ i, 0 < M i) (hMsum : (∑ i : Fin d, M i) = (d : ℝ))
    (hTpos : ∀ i, 0 < T i)
    (hTemp : ∀ i, T i = (d : ℝ) - qDim d * M i)
    (hFisher : ∀ i, 1 / T i ≤ I i)
    (hUpos : 0 < hotMass M) :
    0 ≤ highX M I (hotMass M) ∧
    (hotMass M / (1 - hotMass M)) ^ 2 *
        (highX M I (hotMass M) ^ 2 + highY M I (hotMass M) ^ 2) =
      xSquareSum (highCoordinateX M I) ∧
    (9 : ℝ) / 2 ≤ highY M I (hotMass M) ^ 2 ∧
    (d : ℝ) ^ 2 / qDim d ≤ highY M I (hotMass M) ^ 2 ∧
    highZ M I ≤ (hotMass M / (1 - hotMass M)) ^ 2 * highX M I (hotMass M) := by
  let U := hotMass M
  let rho := U / (1 - U)
  let x := highCoordinateX M I
  have hUlt : U < 1 := by simpa [U] using hotMass_lt_one hd M T hMpos hMsum hTpos hTemp
  have hrho : 0 < rho := div_pos hUpos (by dsimp [U] at hUlt ⊢; linarith)
  have hq : 0 < qDim d := qDim_pos hd
  have hdq : (d : ℝ) = qDim d + 1 := by dsimp [qDim]; ring
  have hJensen : rho ≤ ∑ i ∈ coldSet M, (M i - 1) / T i := by
    simpa [rho, U] using cold_jensen_actual hd M T hTpos hTemp hMsum hUpos hUlt
  have hCsum : (∑ i ∈ coldSet M, (M i - 1)) = U := by
    simpa [U] using cold_deviation_sum_eq_hotMass M hMsum
  have hCnonempty : (coldSet M).Nonempty := by
    by_contra hn
    have he : coldSet M = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [he] at hCsum
    simp at hCsum
    linarith [hUpos]
  have hCardR : ((coldSet M).card : ℝ) ≤ qDim d := by
    have hH := hot_nonempty_of_hotMass_pos M hUpos
    have hn := cold_card_le_of_hot_nonempty M hH
    have hc : ((coldSet M).card : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hn
    have hqeq : ((d - 1 : ℕ) : ℝ) = qDim d := by
      simp [qDim, Nat.cast_sub (by omega : 1 ≤ d)]
    rw [hqeq] at hc
    exact hc
  have hdelta : ∀ i ∈ coldSet M, 0 ≤ M i - 1 := by
    intro i hi
    have hnot : ¬ M i < 1 := by simpa [coldSet, hotSet] using hi
    linarith [le_of_not_gt hnot]
  have hxi : ∀ i ∈ coldSet M, (d : ℝ) * (M i - 1) / T i ≤ x i := by
    intro i hi
    have hmiT : M i / T i ≤ M i * I i := by
      have hm := mul_le_mul_of_nonneg_left (hFisher i) (le_of_lt (hMpos i))
      simpa [div_eq_mul_inv, mul_comm] using hm
    have hidentity : M i / T i - 1 = (d : ℝ) * (M i - 1) / T i := by
      field_simp [ne_of_gt (hTpos i)]
      rw [hTemp i]
      dsimp [qDim]
      ring
    unfold x highCoordinateX
    calc
      M i * I i - 1 ≥ M i / T i - 1 := by linarith
      _ = (d : ℝ) * (M i - 1) / T i := hidentity
  have hsumX : (d : ℝ) * rho ≤ ∑ i ∈ coldSet M, x i := by
    have hm := mul_le_mul_of_nonneg_left hJensen (by positivity : 0 ≤ (d : ℝ))
    calc
      (d : ℝ) * rho ≤ (d : ℝ) * (∑ i ∈ coldSet M, (M i - 1) / T i) := hm
      _ = ∑ i ∈ coldSet M, (d : ℝ) * ((M i - 1) / T i) := by
        rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ coldSet M, x i := by
        apply Finset.sum_le_sum
        intro i hi
        have hterm := hxi i hi
        have heq : (d : ℝ) * ((M i - 1) / T i) =
            (d : ℝ) * (M i - 1) / T i := by ring
        rw [heq]
        exact hterm
  have hXSqPos : 0 ≤ ∑ i ∈ coldSet M, x i ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsumXpos : 0 ≤ ∑ i ∈ coldSet M, x i := by
    have hdpos : 0 ≤ (d : ℝ) := by positivity
    exact le_trans (mul_nonneg hdpos hrho.le) hsumX
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (coldSet M) x (fun _ => (1 : ℝ))
  have hcs' : (∑ i ∈ coldSet M, x i) ^ 2 ≤
      (coldSet M).card * (∑ i ∈ coldSet M, x i ^ 2) := by
    simpa [mul_comm] using hcs
  have hsumSqLower : ((d : ℝ) * rho) ^ 2 ≤
      qDim d * (∑ i ∈ coldSet M, x i ^ 2) := by
    have hdp : 0 ≤ (d : ℝ) * rho := by positivity
    have hp : 0 ≤ (∑ i ∈ coldSet M, x i - (d : ℝ) * rho) *
        (∑ i ∈ coldSet M, x i + (d : ℝ) * rho) :=
      mul_nonneg (sub_nonneg.mpr hsumX) (add_nonneg hsumXpos hdp)
    have hcardMul := mul_le_mul_of_nonneg_right hCardR hXSqPos
    nlinarith [hcs', hcardMul, hp]
  have hsumSqLower' : (d : ℝ) ^ 2 * rho ^ 2 ≤
      qDim d * (∑ i ∈ coldSet M, x i ^ 2) := by
    nlinarith [hsumSqLower]
  have hYsq : rho ^ 2 * highY M I U ^ 2 =
      ∑ i ∈ coldSet M, x i ^ 2 := by
    simpa [rho, x, U] using highY_sq_formula M I U hUpos hUlt
  have hbase : (d : ℝ) ^ 2 ≤ qDim d * highY M I U ^ 2 := by
    have hscaled : (d : ℝ) ^ 2 * rho ^ 2 ≤
        (qDim d * highY M I U ^ 2) * rho ^ 2 := by
      calc
        (d : ℝ) ^ 2 * rho ^ 2 ≤
            qDim d * (∑ i ∈ coldSet M, x i ^ 2) := hsumSqLower'
        _ = (qDim d * highY M I U ^ 2) * rho ^ 2 := by
          rw [← hYsq]
          ring
    have hrhoSq : 0 < rho ^ 2 := sq_pos_of_pos hrho
    have hscaled' : (d : ℝ) ^ 2 * rho ^ 2 ≤
        (qDim d * highY M I U ^ 2) * rho ^ 2 := hscaled
    exact (mul_le_mul_iff_of_pos_right hrhoSq).mp hscaled'
  have hfrac : (9 : ℝ) / 2 ≤ (d : ℝ) ^ 2 / qDim d := by
    have hpoly : 0 ≤ (2 * qDim d - 1) * (qDim d - 2) :=
      mul_nonneg (by linarith [qDim_ge_two hd]) (by linarith [qDim_ge_two hd])
    rw [le_div_iff₀ hq]
    nlinarith [hpoly, hdq]
  have hYlower : (9 : ℝ) / 2 ≤ highY M I U ^ 2 := by
    have hlow : (d : ℝ) ^ 2 / qDim d ≤ highY M I U ^ 2 :=
      (div_le_iff₀ hq).2 (by simpa [mul_comm] using hbase)
    exact hfrac.trans hlow
  have hYdimension : (d : ℝ) ^ 2 / qDim d ≤ highY M I U ^ 2 :=
    (div_le_iff₀ hq).2 (by simpa [mul_comm] using hbase)
  have hXsq : rho ^ 2 * highX M I U ^ 2 =
      ∑ i ∈ hotSet M, x i ^ 2 := by
    simpa [rho, x, U] using highX_sq_formula M I U hUpos hUlt
  have hXY : rho ^ 2 * (highX M I U ^ 2 + highY M I U ^ 2) =
      xSquareSum x := by
    unfold xSquareSum
    rw [show (∑ i : Fin d, x i ^ 2) =
        (∑ i ∈ hotSet M, x i ^ 2) + (∑ i ∈ coldSet M, x i ^ 2) by
      simpa [coldSet] using
        (Finset.sum_add_sum_compl (hotSet M) (fun i => x i ^ 2)).symm]
    nlinarith [hXsq, hYsq]
  have hXnonneg : 0 ≤ highX M I U := by
    unfold highX
    positivity
  have hHotDefLe : ∀ i ∈ hotSet M, 1 - M i ≤ U := by
    intro i hi
    have hs := Finset.single_le_sum
      (f := fun j => 1 - M j)
      (fun j hj => by linarith [(Finset.mem_filter.mp hj).2]) hi
    simpa [hotMass, U] using hs
  have hHotZsum : (∑ i ∈ hotSet M, (1 - M i) / M i) ≤ rho := by
    have hterms : ∀ i ∈ hotSet M, (1 - M i) / M i ≤
        (1 - M i) / (1 - U) := by
      intro i hi
      have hnum : 0 ≤ 1 - M i := by linarith [(Finset.mem_filter.mp hi).2]
      have hden : 0 < 1 - U := by linarith [hUlt]
      have hlow : 1 - U ≤ M i := by linarith [hHotDefLe i hi]
      exact div_le_div_of_nonneg_left hnum hden hlow
    calc
      (∑ i ∈ hotSet M, (1 - M i) / M i) ≤
          ∑ i ∈ hotSet M, (1 - M i) / (1 - U) :=
        Finset.sum_le_sum fun i hi => hterms i hi
      _ = hotMass M / (1 - U) := by
        rw [← Finset.sum_div]
        rfl
      _ = rho := by rfl
  have hZhotNonneg : ∀ i ∈ hotSet M, 0 ≤ (1 - M i) / M i := by
    intro i hi
    exact div_nonneg (by linarith [(Finset.mem_filter.mp hi).2]) (hMpos i).le
  have hZhotSq : (∑ i ∈ hotSet M, ((1 - M i) / M i) ^ 2) ≤ rho ^ 2 := by
    have hsumSq := Finset.sum_sq_le_sq_sum_of_nonneg hZhotNonneg
    have hsumNonneg : 0 ≤ ∑ i ∈ hotSet M, (1 - M i) / M i :=
      Finset.sum_nonneg hZhotNonneg
    nlinarith [hsumSq, hHotZsum, hsumNonneg]
  have hHotCross : (∑ i ∈ hotSet M, ((1 - M i) / M i) * x i) ≤
      rho * Real.sqrt (∑ i ∈ hotSet M, x i ^ 2) := by
    let c := ∑ i ∈ hotSet M, ((1 - M i) / M i) * x i
    let b := rho * Real.sqrt (∑ i ∈ hotSet M, x i ^ 2)
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (hotSet M)
      (fun i => (1 - M i) / M i) x
    have hCS' : c ^ 2 ≤
        (∑ i ∈ hotSet M, ((1 - M i) / M i) ^ 2) *
          (∑ i ∈ hotSet M, x i ^ 2) := by simpa [c] using hCS
    have hhotSqNonneg : 0 ≤ ∑ i ∈ hotSet M, x i ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hprod := mul_le_mul_of_nonneg_right hZhotSq hhotSqNonneg
    have hcSq : c ^ 2 ≤ rho ^ 2 * (∑ i ∈ hotSet M, x i ^ 2) := by
      nlinarith [hCS', hprod]
    have hbNonneg : 0 ≤ b := mul_nonneg hrho.le (Real.sqrt_nonneg _)
    have hbSq : b ^ 2 = rho ^ 2 * (∑ i ∈ hotSet M, x i ^ 2) := by
      dsimp [b]
      rw [mul_pow, Real.sq_sqrt hhotSqNonneg]
    by_cases hcb : c ≤ b
    · simpa [c, b] using hcb
    · have hgt : b < c := lt_of_not_ge hcb
      have hsumPos : 0 < c + b := by linarith
      have hdiff : 0 < (c - b) * (c + b) := mul_pos (by linarith) hsumPos
      nlinarith [hcSq, hbSq, hdiff]
  have hHotZAx : ∀ i ∈ hotSet M,
      highCoordinateZ M I i = (1 - M i) / M i + ((1 - M i) / M i) * x i := by
    intro i hi
    change (1 - M i) / M i * (M i * I i) =
      (1 - M i) / M i + ((1 - M i) / M i) * (M i * I i - 1)
    field_simp [ne_of_gt (hMpos i)]
    ring
  have hColdZA : ∀ i ∈ coldSet M,
      highCoordinateZ M I i ≤ -((M i - 1) / T i) := by
    intro i hi
    have hnot : ¬ M i < 1 := by simpa [coldSet, hotSet] using hi
    have hdeltaPos : 0 ≤ M i - 1 := by linarith [le_of_not_gt hnot]
    have hTineq : (M i - 1) / T i ≤ (M i - 1) * I i := by
      have hm := mul_le_mul_of_nonneg_left (hFisher i) hdeltaPos
      simpa [div_eq_mul_inv, mul_comm] using hm
    have hZAeq : highCoordinateZ M I i = -((M i - 1) * I i) := by
      unfold highCoordinateZ
      field_simp [ne_of_gt (hMpos i)]
      ring
    rw [hZAeq]
    linarith [hTineq]
  have hColdZsum : (∑ i ∈ coldSet M, highCoordinateZ M I i) ≤ -rho := by
    calc
      (∑ i ∈ coldSet M, highCoordinateZ M I i) ≤
          -∑ i ∈ coldSet M, (M i - 1) / T i := by
        calc
          (∑ i ∈ coldSet M, highCoordinateZ M I i) ≤
              ∑ i ∈ coldSet M, -((M i - 1) / T i) :=
            Finset.sum_le_sum fun i hi => hColdZA i hi
          _ = -∑ i ∈ coldSet M, (M i - 1) / T i := by rw [Finset.sum_neg_distrib]
      _ ≤ -rho := by linarith [hJensen]
  have hZsplit : highZ M I =
      (∑ i ∈ hotSet M, highCoordinateZ M I i) +
      (∑ i ∈ coldSet M, highCoordinateZ M I i) := by
    unfold highZ
    simpa [coldSet] using
      (Finset.sum_add_sum_compl (hotSet M) (fun i => highCoordinateZ M I i)).symm
  have hHotZsum' : (∑ i ∈ hotSet M, highCoordinateZ M I i) =
      (∑ i ∈ hotSet M, (1 - M i) / M i) +
      (∑ i ∈ hotSet M, ((1 - M i) / M i) * x i) := by
    calc
      (∑ i ∈ hotSet M, highCoordinateZ M I i) =
          ∑ i ∈ hotSet M, ((1 - M i) / M i + ((1 - M i) / M i) * x i) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hHotZAx i hi
      _ = _ := Finset.sum_add_distrib
  have hcancel : highZ M I ≤ rho ^ 2 * highX M I U := by
    rw [hZsplit, hHotZsum']
    have hscale := highX_scale_formula M I U hUpos hUlt
    have hscale' : rho * highX M I U =
        Real.sqrt (∑ i ∈ hotSet M, x i ^ 2) := by simpa [rho] using hscale
    rw [hscale'.symm] at hHotCross
    nlinarith [hHotZsum, hHotCross, hColdZsum]
  exact ⟨hXnonneg, hXY, hYlower, hYdimension, hcancel⟩

lemma pair_rows_upper_bound {d : ℕ} (hd : 3 ≤ d)
    (M T I : Fin d → ℝ) (hMpos : ∀ i, 0 < M i)
    (hMsum : (∑ i : Fin d, M i) = (d : ℝ))
    (hTpos : ∀ i, 0 < T i)
    (hTemp : ∀ i, T i = (d : ℝ) - qDim d * M i)
    (hFisher : ∀ i, 1 / T i ≤ I i)
    (hUpos : 0 < hotMass M) :
    highPairTotal M I ≤ (d : ℝ) * (hotMass M / (1 - hotMass M)) ^ 2 *
      (4 + highW M I (hotMass M) ^ 2 / 8) := by
  classical
  let U := hotMass M
  let rho := U / (1 - U)
  let X := highX M I U
  let Y := highY M I U
  let W := highW M I U
  let S := highAnisotropy M
  let D := (d : ℝ) * S
  let r := fun i j => highPair M i j
  let row := fun i => highPairRow M i
  let x := highCoordinateX M I
  have hUlt : U < 1 := by simpa [U] using hotMass_lt_one hd M T hMpos hMsum hTpos hTemp
  have hrho : 0 < rho := div_pos hUpos (by dsimp [U] at hUlt ⊢; linarith)
  have hq : 0 < qDim d := qDim_pos hd
  have hbounds := hotcold_cancellation_bounds hd M T I hMpos hMsum hTpos hTemp hFisher hUpos
  have hXpos : 0 ≤ X := by simpa [X, U] using hbounds.1
  have hXY : rho ^ 2 * (X ^ 2 + Y ^ 2) = xSquareSum x := by
    simpa [rho, X, Y, U] using hbounds.2.1
  have hWsq : W ^ 2 = X ^ 2 + Y ^ 2 := by
    dsimp [W]
    exact Real.sq_sqrt (add_nonneg (sq_nonneg X) (sq_nonneg Y))
  have hWpos : 0 ≤ W := by
    dsimp [W]
    exact Real.sqrt_nonneg _
  have hxsq : xSquareSum x = rho ^ 2 * W ^ 2 := by
    calc
      xSquareSum x = rho ^ 2 * (X ^ 2 + Y ^ 2) := hXY.symm
      _ = rho ^ 2 * W ^ 2 := by rw [hWsq]
  have hSpos : 0 ≤ S := by
    unfold S highAnisotropy
    exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hMpos i).le
  have hSbound := anisotropy_hot_cold_bound M hMpos hMsum hUlt
  let y := 2 * U / (1 + U)
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hy1 : y ≤ 1 := by
    dsimp [y]
    apply (div_le_iff₀ (by linarith [hotMass_nonneg M])).2
    linarith [hUlt]
  have hrhoEq : rho = U / (1 - U) := rfl
  have hyEq : y = 2 * U / (1 + U) := rfl
  have hden1 : 1 - U ≠ 0 := ne_of_gt (by linarith)
  have hden2 : 1 + U ≠ 0 := ne_of_gt (by linarith [hUpos])
  have hsumEq : U ^ 2 / (1 - U) + U ^ 2 / (1 + U) = rho * y := by
    rw [hrhoEq, hyEq]
    field_simp [hden1, hden2]
    ring
  have hsumEq' : U ^ 2 / (1 - U) + U ^ 2 / (1 + U) =
      2 * rho ^ 2 * (1 - y) := by
    rw [hrhoEq, hyEq]
    field_simp [hden1, hden2]
    ring
  have hS1 : S ≤ rho * y := by simpa [S, U] using hSbound.trans_eq hsumEq
  have hS2 : S ≤ 2 * rho ^ 2 * (1 - y) := by simpa [S, U] using hSbound.trans_eq hsumEq'
  have htotal : (∑ i : Fin d, ∑ j : Fin d, r i j) = 2 * D := by
    calc
      (∑ i : Fin d, ∑ j : Fin d, r i j) =
          (2 * (d : ℝ)) * S := by
        simpa [r, S, highPair, highAnisotropy, Landau.Coordinate.imbalance] using
          (Landau.Coordinate.price_sum M hMsum hMpos)
      _ = 2 * D := by dsimp [D]; ring
  have hsymm : ∀ i j, r i j = r j i := by
    intro i j
    simp [r, highPair, Landau.Coordinate.price_comm]
  have hdiag : ∀ i, r i i = 0 := by
    intro i
    simp [r, highPair, Landau.Coordinate.price]
  have hrnonneg : ∀ i j, 0 ≤ r i j := by
    intro i j
    dsimp [r, highPair, Landau.Coordinate.price]
    exact div_nonneg (sq_nonneg _) (mul_pos (hMpos i) (hMpos j)).le
  have hrowSq : (∑ i : Fin d, (row i) ^ 2) ≤ 2 * D ^ 2 := by
    simpa [row, r, highPairRow, highPair] using
      (row_square_sum_bound r D hsymm hdiag hrnonneg htotal)
  have hrowSum : (∑ i : Fin d, row i) = 2 * D := by
    simpa [row, r, highPairRow, highPair] using htotal
  have hcross : (∑ i : Fin d, row i * x i) ≤
      Real.sqrt 2 * D * rho * W := by
    let c := ∑ i : Fin d, row i * x i
    let b := Real.sqrt 2 * D * rho * W
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ row x
    have hCS' : c ^ 2 ≤ (∑ i : Fin d, row i ^ 2) * (∑ i : Fin d, x i ^ 2) := by
      simpa [c, xSquareSum] using hCS
    have hxnonneg : 0 ≤ xSquareSum x :=
      Finset.sum_nonneg fun i _ => sq_nonneg (x i)
    have hrows := mul_le_mul_of_nonneg_right hrowSq hxnonneg
    have hcSq : c ^ 2 ≤ 2 * D ^ 2 * (rho ^ 2 * W ^ 2) := by
      have hcSq' : c ^ 2 ≤ 2 * D ^ 2 * xSquareSum x := le_trans hCS' hrows
      rw [hxsq] at hcSq'
      exact hcSq'
    have hDpos : 0 ≤ D := mul_nonneg (by positivity) hSpos
    have hbpos : 0 ≤ b := by
      dsimp [b]
      positivity
    have hbSq : b ^ 2 = 2 * D ^ 2 * (rho ^ 2 * W ^ 2) := by
      dsimp [b]
      calc
        (Real.sqrt 2 * D * rho * W) ^ 2 =
            (Real.sqrt 2) ^ 2 * D ^ 2 * rho ^ 2 * W ^ 2 := by ring
        _ = 2 * D ^ 2 * (rho ^ 2 * W ^ 2) := by
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          ring
    have hcbSq : c ^ 2 ≤ b ^ 2 := by rw [hbSq]; exact hcSq
    exact le_of_sq_le hbpos (by simpa [c, b] using hcbSq)
  have hPidentity : highPairTotal M I =
      (∑ i : Fin d, row i) + (∑ i : Fin d, row i * x i) := by
    change (∑ i : Fin d, (∑ j : Fin d, Landau.Coordinate.price (M i) (M j)) *
        (M i * I i)) = _
    calc
      ∑ i : Fin d, (∑ j : Fin d,
          Landau.Coordinate.price (M i) (M j)) * (M i * I i) =
          ∑ i : Fin d, (∑ j : Fin d,
          Landau.Coordinate.price (M i) (M j)) *
            (1 + (M i * I i - 1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = (∑ i : Fin d, row i) + (∑ i : Fin d, row i * x i) := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
        simp only [mul_one]
        rfl
  have hPraw : highPairTotal M I ≤ 2 * D + Real.sqrt 2 * D * rho * W := by
    rw [hPidentity, hrowSum]
    linarith
  have hPairScalar := pair_scalar_bound U rho y W
    (hotMass_nonneg M) hUlt hrhoEq hyEq hWpos
  have hpairBound : highPairTotal M I ≤
      (d : ℝ) * rho ^ 2 * (4 + W ^ 2 / 8) := by
    calc
      highPairTotal M I ≤ 2 * D + Real.sqrt 2 * D * rho * W := hPraw
      _ = (d : ℝ) * (2 * S + Real.sqrt 2 * S * rho * W) := by dsimp [D]; ring
      _ ≤ (d : ℝ) * (4 * rho ^ 2 * (1 - y) + Real.sqrt 2 * rho ^ 2 * y * W) := by
        have hfirst : 2 * S ≤ 4 * rho ^ 2 * (1 - y) := by linarith [hS2]
        have hsecond : Real.sqrt 2 * S * rho * W ≤
            Real.sqrt 2 * rho ^ 2 * y * W := by
          have hp := mul_le_mul_of_nonneg_right hS1
            (mul_nonneg (Real.sqrt_nonneg (2 : ℝ))
              (mul_nonneg hrho.le hWpos))
          nlinarith [hp]
        exact mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (by positivity)
      _ = (d : ℝ) * rho ^ 2 * (4 * (1 - y) + Real.sqrt 2 * y * W) := by ring
      _ ≤ (d : ℝ) * rho ^ 2 * (4 + W ^ 2 / 8) := by
        exact mul_le_mul_of_nonneg_left hPairScalar (by positivity)
  simpa [rho, U, W] using hpairBound

lemma remainder_bound_positive {d : ℕ} (hd : 3 ≤ d)
    (M T I : Fin d → ℝ) (hMpos : ∀ i, 0 < M i)
    (hMsum : (∑ i : Fin d, M i) = (d : ℝ))
    (hTpos : ∀ i, 0 < T i)
    (hTemp : ∀ i, T i = (d : ℝ) - qDim d * M i)
    (hFisher : ∀ i, 1 / T i ≤ I i)
    (hUpos : 0 < hotMass M) :
    highRemainder M ≤
      (hotMass M / (1 - hotMass M)) ^ 2 *
        highY M I (hotMass M) ^ 2 / 21 := by
  classical
  let U := hotMass M
  let rho := U / (1 - U)
  let S := highAnisotropy M
  have hUlt : U < 1 := by
    simpa [U] using hotMass_lt_one hd M T hMpos hMsum hTpos hTemp
  have hrho : 0 < rho := div_pos hUpos (by dsimp [U] at hUlt ⊢; linarith)
  have hq := qDim_pos hd
  have hk := angularCoeff_pos hd
  have hden1 : 1 - U ≠ 0 := ne_of_gt (by linarith)
  have hden2 : 1 + U ≠ 0 := ne_of_gt (by linarith [hUpos])
  have hSnonneg : 0 ≤ S := by
    unfold S highAnisotropy
    exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hMpos i).le
  have hSraw := anisotropy_hot_cold_bound M hMpos hMsum hUlt
  have hrawle : U ^ 2 / (1 - U) + U ^ 2 / (1 + U) ≤ rho := by
    have hdenprod : 0 < 1 - U ^ 2 := by
      nlinarith [hUlt, hUpos]
    have heq : U ^ 2 / (1 - U) + U ^ 2 / (1 + U) =
        2 * U ^ 2 / (1 - U ^ 2) := by
      field_simp [hden1, hden2]
      ring
    rw [heq]
    dsimp [rho]
    rw [div_le_div_iff₀ hdenprod (by linarith : 0 < 1 - U)]
    have hp : 0 ≤ U * (1 - U) := mul_nonneg hUpos.le (by linarith)
    nlinarith [hp]
  have hSle : S ≤ rho := by
    have hSraw' : S ≤ U ^ 2 / (1 - U) + U ^ 2 / (1 + U) := by
      simpa [S, U] using hSraw
    exact hSraw'.trans hrawle
  have hSsq : S ^ 2 ≤ rho ^ 2 := by nlinarith [hSle, hSnonneg, hrho.le]
  have hbounds := hotcold_cancellation_bounds hd M T I hMpos hMsum
    hTpos hTemp hFisher hUpos
  have hYdim : (d : ℝ) ^ 2 / qDim d ≤ highY M I U ^ 2 := by
    simpa [U] using hbounds.2.2.2.1
  have hpoly : 3 * (qDim d + 2) ^ 2 ≤
      4 * qDim d * (4 * qDim d - 1) := by
    nlinarith [qDim_ge_two hd]
  have hkey : 21 ≤ 56 * qDim d * angularCoeff d := by
    dsimp [angularCoeff]
    have hden : qDim d + 2 ≠ 0 := by positivity
    field_simp [hden]
    nlinarith [hpoly]
  have hdenL : 0 < 56 * qDim d ^ 2 * angularCoeff d := by positivity
  have hdenR : 0 < 21 * qDim d := by positivity
  have hratio :
      1 / (56 * qDim d ^ 2 * angularCoeff d) ≤ 1 / (21 * qDim d) := by
    rw [div_le_div_iff₀ hdenL hdenR]
    nlinarith [hkey, hq]
  have hratio' :
      (56 * qDim d ^ 2 * angularCoeff d)⁻¹ ≤ (21 * qDim d)⁻¹ := by
    simpa [one_div] using hratio
  have hdenInv : 0 ≤ (56 * qDim d ^ 2 * angularCoeff d)⁻¹ := by positivity
  have hprod : (d : ℝ) ^ 2 * S ^ 2 ≤ (d : ℝ) ^ 2 * rho ^ 2 := by
    exact mul_le_mul_of_nonneg_left hSsq (sq_nonneg (d : ℝ))
  calc
    highRemainder M =
        ((d : ℝ) ^ 2 * S ^ 2) *
          (56 * qDim d ^ 2 * angularCoeff d)⁻¹ := by
      dsimp [highRemainder, S]
      rw [div_eq_mul_inv]
      congr 1
      ring
    _ ≤ ((d : ℝ) ^ 2 * rho ^ 2) *
          (56 * qDim d ^ 2 * angularCoeff d)⁻¹ :=
      mul_le_mul_of_nonneg_right hprod hdenInv
    _ ≤ ((d : ℝ) ^ 2 * rho ^ 2) * (21 * qDim d)⁻¹ := by
      exact mul_le_mul_of_nonneg_left hratio' (by positivity)
    _ = rho ^ 2 * ((d : ℝ) ^ 2 / qDim d) / 21 := by
      field_simp [ne_of_gt hq]
    _ ≤ rho ^ 2 * highY M I U ^ 2 / 21 := by
      have hY := mul_le_mul_of_nonneg_left hYdim (sq_nonneg rho)
      nlinarith [hY]
    _ = (hotMass M / (1 - hotMass M)) ^ 2 *
          highY M I (hotMass M) ^ 2 / 21 := by
      simp [rho, U]

lemma highW_sq_formula {d : ℕ} (M I : Fin d → ℝ) (U : ℝ) :
    highW M I U ^ 2 = highX M I U ^ 2 + highY M I U ^ 2 := by
  unfold highW
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

lemma square_sum_hot_cold {d : ℕ} (M I : Fin d → ℝ) :
    xSquareSum (highCoordinateX M I) =
      (∑ i ∈ hotSet M, (highCoordinateX M I i) ^ 2) +
      (∑ i ∈ coldSet M, (highCoordinateX M I i) ^ 2) := by
  unfold xSquareSum
  simpa [coldSet] using
    (Finset.sum_add_sum_compl (hotSet M)
      (fun i => (highCoordinateX M I i) ^ 2)).symm

/--
The scalar closure of (10).  The parameters `Z`, `P`, and `E` stand for
`Σ zᵢ Aᵢ`, `Σ Rᵢ Aᵢ`, and the final nonnegative remainder in (10).
The hypotheses `hcancel`, `hpair`, and `hrem` are precisely the three bounds
proved in the cancellation and pair-term paragraphs of Section 4.
-/
theorem close_from_10_and_scalar_bounds
    {d : ℕ} (hd : 3 ≤ d)
    (x : Fin d → ℝ) (J Phi rho X Y W Z P E : ℝ)
    (hbranch : rho = 0 ∨ 0 < rho)
    (hX : 0 ≤ X)
    (hY : 0 < rho → (9 : ℝ) / 2 ≤ Y ^ 2)
    (hW : W ^ 2 = X ^ 2 + Y ^ 2)
    (hXY : rho ^ 2 * (X ^ 2 + Y ^ 2) ≤ xSquareSum x)
    (h10 : Phi + 2 * normalizedDefect x J +
        (angularCoeff d / 8) * J ^ 2 ≤
      -2 * xSquareSum x +
        (4 * (d : ℝ) / qDim d) * Z +
        (9 / (16 * qDim d)) * P + E)
    (hcancel : Z ≤ rho ^ 2 * X)
    (hpair : P ≤ (d : ℝ) * rho ^ 2 * (4 + W ^ 2 / 8))
    (hrem : 0 < rho → E ≤ rho ^ 2 * Y ^ 2 / 21)
    (hrem_zero : rho = 0 → E ≤ 0) :
    Phi + 2 * normalizedDefect x J ≤
      -((normalizedDefect x J) ^ 2 / (64 * (d : ℝ))) - rho ^ 2 / 128 := by
  have hdreal : 3 ≤ (d : ℝ) := by exact_mod_cast hd
  have hqpos := qDim_pos hd
  have hqtwo := qDim_ge_two hd
  have hkpos := angularCoeff_pos hd
  have hratio := dim_div_q_le_three_halves hd
  have hcoeff : 4 * (d : ℝ) / qDim d ≤ 6 := by
    have heq : 4 * (d : ℝ) / qDim d = 4 * ((d : ℝ) / qDim d) := by
      field_simp [ne_of_gt hqpos]
    rw [heq]
    nlinarith [hratio]
  have hpaircoeff : (9 / (16 * qDim d)) * (d : ℝ) ≤ 27 / 32 := by
    have ht := mul_le_mul_of_nonneg_right hratio (by norm_num : (0 : ℝ) ≤ 9 / 16)
    have heq : (9 / (16 * qDim d)) * (d : ℝ) =
        (9 / 16 : ℝ) * ((d : ℝ) / qDim d) := by
      field_simp [ne_of_gt hqpos]
    rw [heq]
    nlinarith [ht]
  have hDcs := quadratic_closure_bound hd x J
  have hDnonneg : 0 < 64 * (d : ℝ) := by positivity
  have hDdiv : (normalizedDefect x J) ^ 2 / (64 * (d : ℝ)) ≤ defectBudget J x :=
    (div_le_iff₀ hDnonneg).2 (by nlinarith [hDcs])
  have hzcoef : 0 ≤ 4 * (d : ℝ) / qDim d := by positivity
  have hpcoef : 0 ≤ (9 / (16 * qDim d)) := by positivity
  have hfactor : 0 ≤ 4 + W ^ 2 / 8 := by positivity
  have hrho2 : 0 ≤ rho ^ 2 := sq_nonneg _
  have hzero_case : rho = 0 →
      Phi + 2 * normalizedDefect x J + defectBudget J x ≤ 0 := by
    intro hrho
    have hzm := hcancel
    have hpm := hpair
    have hem := hrem_zero hrho
    have hz0 : Z ≤ 0 := by simpa [hrho] using hzm
    have hp0 : P ≤ 0 := by simpa [hrho] using hpm
    have hsnonneg : 0 ≤ xSquareSum x := by
      unfold xSquareSum
      exact Finset.sum_nonneg fun i _ => sq_nonneg (x i)
    have hzterm : (4 * (d : ℝ) / qDim d) * Z ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hzcoef hz0
    have hpterm : (9 / (16 * qDim d)) * P ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpcoef hp0
    have h10plus : Phi + 2 * normalizedDefect x J +
        (angularCoeff d / 8) * J ^ 2 + (5 / 256 : ℝ) * xSquareSum x ≤
        (-2 * xSquareSum x + (4 * (d : ℝ) / qDim d) * Z +
          (9 / (16 * qDim d)) * P + E) + (5 / 256 : ℝ) * xSquareSum x := by
      linarith [h10]
    have hkey : Phi + 2 * normalizedDefect x J +
        (angularCoeff d / 8) * J ^ 2 + (5 / 256 : ℝ) * xSquareSum x ≤ 0 := by
      linarith [h10plus, hzterm, hpterm, hsnonneg, hem]
    calc
      Phi + 2 * normalizedDefect x J + defectBudget J x =
          Phi + 2 * normalizedDefect x J + (angularCoeff d / 8) * J ^ 2 +
            (5 / 256 : ℝ) * xSquareSum x := by
        simp [defectBudget]
        ring_nf
      _ ≤ 0 := hkey
  have hpositive_case : 0 < rho →
      Phi + 2 * normalizedDefect x J + defectBudget J x ≤
        -(27 : ℝ) / 560 * rho ^ 2 := by
    intro hrho
    have hY := hY hrho
    have hzmul : (4 * (d : ℝ) / qDim d) * Z ≤
        (4 * (d : ℝ) / qDim d) * (rho ^ 2 * X) :=
      mul_le_mul_of_nonneg_left hcancel hzcoef
    have hpmul : (9 / (16 * qDim d)) * P ≤
        (9 / (16 * qDim d)) * ((d : ℝ) * rho ^ 2 * (4 + W ^ 2 / 8)) :=
      mul_le_mul_of_nonneg_left hpair hpcoef
    have hcross1 : (4 * (d : ℝ) / qDim d) * (rho ^ 2 * X) ≤
        6 * (rho ^ 2 * X) := by
      exact mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hrho2 hX)
    have hcross2 : (9 / (16 * qDim d)) *
        ((d : ℝ) * rho ^ 2 * (4 + W ^ 2 / 8)) ≤
        (27 / 32 : ℝ) * (rho ^ 2 * (4 + W ^ 2 / 8)) := by
      have hbase : 0 ≤ rho ^ 2 * (4 + W ^ 2 / 8) := mul_nonneg hrho2 hfactor
      have hmul := mul_le_mul_of_nonneg_right hpaircoeff hbase
      convert hmul using 1
      ring
    have hbound : Phi + 2 * normalizedDefect x J + defectBudget J x ≤
        -(507 : ℝ) / 256 * xSquareSum x +
        6 * rho ^ 2 * X +
        (27 / 32 : ℝ) * (rho ^ 2 * (4 + W ^ 2 / 8)) +
        rho ^ 2 * Y ^ 2 / 21 := by
      have h10plus : Phi + 2 * normalizedDefect x J +
          (angularCoeff d / 8) * J ^ 2 + (5 / 256 : ℝ) * xSquareSum x ≤
          (-2 * xSquareSum x + (4 * (d : ℝ) / qDim d) * Z +
            (9 / (16 * qDim d)) * P + E) + (5 / 256 : ℝ) * xSquareSum x := by
        linarith [h10]
      calc
        Phi + 2 * normalizedDefect x J +
            defectBudget J x =
            (Phi + 2 * normalizedDefect x J + (angularCoeff d / 8) * J ^ 2) +
              (5 / 256 : ℝ) * xSquareSum x := by
                simp [defectBudget]
                ring_nf
        _ ≤ (-2 * xSquareSum x + (4 * (d : ℝ) / qDim d) * Z +
              (9 / (16 * qDim d)) * P + E) + (5 / 256 : ℝ) * xSquareSum x := by
            exact h10plus
        _ ≤ -(507 : ℝ) / 256 * xSquareSum x +
              6 * rho ^ 2 * X +
              (27 / 32 : ℝ) * (rho ^ 2 * (4 + W ^ 2 / 8)) +
              rho ^ 2 * Y ^ 2 / 21 := by
            linarith [hzmul, hpmul, hcross1, hcross2, hrem hrho]
    have hXY' : rho ^ 2 * W ^ 2 ≤ xSquareSum x := by simpa [hW] using hXY
    have hbound' : Phi + 2 * normalizedDefect x J + defectBudget J x ≤
        rho ^ 2 * (-(15 : ℝ) / 8 * W ^ 2 + 6 * X + 27 / 8 + Y ^ 2 / 21) := by
      nlinarith [hbound, hXY']
    have hopt := terminal_quadratic_estimate X Y hX hY
    have hstrong : Phi + 2 * normalizedDefect x J + defectBudget J x ≤
        -(27 : ℝ) / 560 * rho ^ 2 := by
      have := mul_le_mul_of_nonneg_left hopt hrho2
      nlinarith [hbound']
    exact hstrong
  rcases hbranch with hrho | hrho
  · have hzero := hzero_case hrho
    have hmain : Phi + 2 * normalizedDefect x J ≤
        -defectBudget J x := by linarith
    have hfinal : Phi + 2 * normalizedDefect x J ≤
        -((normalizedDefect x J) ^ 2 / (64 * (d : ℝ))) := by
      calc
        Phi + 2 * normalizedDefect x J ≤ -defectBudget J x := hmain
        _ ≤ -((normalizedDefect x J) ^ 2 / (64 * (d : ℝ))) := by
          have := neg_le_neg hDdiv
          exact this
    simpa [hrho] using hfinal
  · have hstrong := hpositive_case hrho
    have hmain : Phi + 2 * normalizedDefect x J ≤
        -defectBudget J x - (27 : ℝ) / 560 * rho ^ 2 := by linarith
    have hc : (1 : ℝ) / 128 ≤ (27 : ℝ) / 560 := by norm_num
    have hscaled := mul_le_mul_of_nonneg_right hc hrho2
    have hfinal : Phi + 2 * normalizedDefect x J ≤
        -((normalizedDefect x J) ^ 2 / (64 * (d : ℝ))) - rho ^ 2 / 128 := by
      calc
        Phi + 2 * normalizedDefect x J ≤
            -defectBudget J x - (27 : ℝ) / 560 * rho ^ 2 := hmain
        _ ≤ -((normalizedDefect x J) ^ 2 / (64 * (d : ℝ))) - rho ^ 2 / 128 := by
          have hbudget := neg_le_neg hDdiv
          have hbudget' : -defectBudget J x ≤
              -((normalizedDefect x J) ^ 2 / (64 * (d : ℝ))) := hbudget
          linarith [hbudget', hscaled]
    exact hfinal

lemma hotMass_zero_all_one {d : ℕ} (M : Fin d → ℝ)
    (hMsum : (∑ i : Fin d, M i) = (d : ℝ))
    (hUzero : hotMass M = 0) : ∀ i, M i = 1 := by
  classical
  have hMge : ∀ i, 1 ≤ M i := by
    intro i
    by_contra hi
    have hilt : M i < 1 := lt_of_not_ge hi
    have hmem : i ∈ hotSet M :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hilt⟩
    have hs := Finset.single_le_sum
      (f := fun j => 1 - M j)
      (fun j hj => by linarith [(Finset.mem_filter.mp hj).2]) hmem
    change 1 - M i ≤ hotMass M at hs
    rw [hUzero] at hs
    linarith
  have hsumDiff : (∑ i : Fin d, (M i - 1)) = 0 := by
    calc
      (∑ i : Fin d, (M i - 1)) =
          (∑ i : Fin d, M i) - (∑ i : Fin d, (1 : ℝ)) :=
        by simp_rw [Finset.sum_sub_distrib]
      _ = (d : ℝ) - (d : ℝ) := by rw [hMsum]; simp
      _ = 0 := by ring
  intro i
  have hs := Finset.single_le_sum
    (f := fun j => M j - 1)
    (fun j _ => by linarith [hMge j]) (Finset.mem_univ i)
  have hupper : M i - 1 ≤ 0 := by simpa [hsumDiff] using hs
  linarith [hMge i]

/--
The complete finite-dimensional closure of (10) in dimensions at least three.
The only analytic input is `h10`, the explicit scalar form of estimate (10).
All cancellation, pair, and remainder bounds are derived from the stated
temperature, mass, and Fisher information assumptions.
-/
theorem section4_estimate {d : ℕ} (hd : 3 ≤ d)
    (T M I : Fin d → ℝ) (J Phi : ℝ)
    (hMpos : ∀ i, 0 < M i)
    (hMsum : (∑ i : Fin d, M i) = (d : ℝ))
    (hTpos : ∀ i, 0 < T i)
    (hTemp : ∀ i, T i = (d : ℝ) - qDim d * M i)
    (hFisher : ∀ i, 1 / T i ≤ I i)
    (h10 : Phi + 2 * normalizedDefect (highCoordinateX M I) J +
        (angularCoeff d / 8) * J ^ 2 ≤
      -2 * xSquareSum (highCoordinateX M I) +
        (4 * (d : ℝ) / qDim d) * highZ M I +
        (9 / (16 * qDim d)) * highPairTotal M I + highRemainder M) :
    Phi + 2 * normalizedDefect (highCoordinateX M I) J ≤
      -((normalizedDefect (highCoordinateX M I) J) ^ 2 /
          (64 * (d : ℝ))) -
        (hotMass M / (1 - hotMass M)) ^ 2 / 128 := by
  classical
  let U := hotMass M
  let rho := U / (1 - U)
  let X := highX M I U
  let Y := highY M I U
  let W := highW M I U
  let x := highCoordinateX M I
  have hUnonneg : 0 ≤ U := by
    simpa [U] using hotMass_nonneg M
  have hUlt : U < 1 := by
    simpa [U] using hotMass_lt_one hd M T hMpos hMsum hTpos hTemp
  have hden : 0 < 1 - U := by linarith
  have hrhoBranch : rho = 0 ∨ 0 < rho := by
    by_cases hUpos : 0 < U
    · right
      dsimp [rho]
      exact div_pos hUpos hden
    · left
      have hUzero : U = 0 := le_antisymm (le_of_not_gt hUpos) hUnonneg
      simp [rho, hUzero]
  have hWsq : W ^ 2 = X ^ 2 + Y ^ 2 := by
    dsimp [W]
    exact Real.sq_sqrt (add_nonneg (sq_nonneg X) (sq_nonneg Y))
  have hX : 0 ≤ X := by
    by_cases hUpos : 0 < U
    · have hb := hotcold_cancellation_bounds hd M T I hMpos hMsum
        hTpos hTemp hFisher hUpos
      simpa [X, U] using hb.1
    · have hUzero : U = 0 := le_antisymm (le_of_not_gt hUpos) hUnonneg
      simp [X, highX, U, hUzero]
  have hY : 0 < rho → (9 : ℝ) / 2 ≤ Y ^ 2 := by
    intro hrho
    have hUpos : 0 < U := by
      by_contra h
      have hUzero : U = 0 := le_antisymm (le_of_not_gt h) hUnonneg
      simp [rho, hUzero] at hrho
    have hb := hotcold_cancellation_bounds hd M T I hMpos hMsum
      hTpos hTemp hFisher hUpos
    simpa [Y, U] using hb.2.2.1
  have hXY : rho ^ 2 * (X ^ 2 + Y ^ 2) ≤ xSquareSum x := by
    by_cases hUpos : 0 < U
    · have hb := hotcold_cancellation_bounds hd M T I hMpos hMsum
        hTpos hTemp hFisher hUpos
      have heq : rho ^ 2 * (X ^ 2 + Y ^ 2) = xSquareSum x := by
        simpa [rho, X, Y, U, x] using hb.2.1
      exact heq.le
    · have hUzero : U = 0 := le_antisymm (le_of_not_gt hUpos) hUnonneg
      have hrhoZero : rho = 0 := by simp [rho, hUzero]
      rw [hrhoZero]
      unfold xSquareSum
      simpa using (Finset.sum_nonneg fun i _ => sq_nonneg (x i))
  have hcancel : highZ M I ≤ rho ^ 2 * X := by
    by_cases hUpos : 0 < U
    · have hb := hotcold_cancellation_bounds hd M T I hMpos hMsum
        hTpos hTemp hFisher hUpos
      simpa [rho, X, U] using hb.2.2.2.2
    · have hUzero : U = 0 := le_antisymm (le_of_not_gt hUpos) hUnonneg
      have hMone := hotMass_zero_all_one M hMsum (by simpa [U] using hUzero)
      simp [highZ, highCoordinateZ, rho, X, highX, U, hUzero, hMone]
  have hpair : highPairTotal M I ≤
      (d : ℝ) * rho ^ 2 * (4 + W ^ 2 / 8) := by
    by_cases hUpos : 0 < U
    · simpa [rho, W, U] using
        pair_rows_upper_bound hd M T I hMpos hMsum hTpos hTemp hFisher hUpos
    · have hUzero : U = 0 := le_antisymm (le_of_not_gt hUpos) hUnonneg
      have hMone := hotMass_zero_all_one M hMsum (by simpa [U] using hUzero)
      simp [highPairTotal, Landau.Coordinate.pricedRows,
        Landau.Coordinate.price, hMone, rho, U, hUzero, W]
  have hrem : 0 < rho → highRemainder M ≤ rho ^ 2 * Y ^ 2 / 21 := by
    intro hrho
    have hUpos : 0 < U := by
      by_contra h
      have hUzero : U = 0 := le_antisymm (le_of_not_gt h) hUnonneg
      simp [rho, hUzero] at hrho
    have hr := remainder_bound_positive hd M T I hMpos hMsum
      hTpos hTemp hFisher hUpos
    simpa [rho, Y, U] using hr
  have hremZero : rho = 0 → highRemainder M ≤ 0 := by
    intro hrhoZero
    have hUzero : U = 0 := by
      dsimp [rho] at hrhoZero
      exact (div_eq_zero_iff.mp hrhoZero).resolve_right (by linarith)
    have hMone := hotMass_zero_all_one M hMsum (by simpa [U] using hUzero)
    simp [highRemainder, highAnisotropy, hMone]
  have hclose := close_from_10_and_scalar_bounds hd x J Phi rho X Y W
    (highZ M I) (highPairTotal M I) (highRemainder M)
    hrhoBranch hX hY hWsq hXY h10 hcancel hpair hrem hremZero
  simpa [x, rho, U] using hclose

end

end Landau.High
