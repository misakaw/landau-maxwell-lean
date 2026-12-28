module
public import Sharp.Quadrature
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Data.Sym.Card
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Set
open Landau.Velocity
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

abbrev SymQuadratureIndex (d : ℕ) := (Fin d ⊕ Sym2 (Fin d)) ⊕ Unit

theorem symQuadratureIndex_card (d : ℕ) :
    Fintype.card (SymQuadratureIndex d) = d + Nat.choose (d + 1) 2 + 1 := by
  simp [SymQuadratureIndex, Fintype.card_sum, Fintype.card_fin, Sym2.card]

theorem symQuadratureIndex_card_formula (d : ℕ) :
    Fintype.card (SymQuadratureIndex d) = d + d * (d + 1) / 2 + 1 := by
  rw [symQuadratureIndex_card, Nat.choose_two_right]
  simp [Nat.mul_comm]

def symQuadratureFeature {d : ℕ} (f : Space d → ℝ) (x : Space d) :
    SymQuadratureIndex d → ℝ
  | .inl (.inl i) => x i
  | .inl (.inr z) => Sym2.lift ⟨fun i j => x i * x j, fun i j => by ring⟩ z
  | .inr _ => f x

theorem continuous_symQuadratureFeature {d : ℕ} {f : Space d → ℝ}
    (hf : Continuous f) : Continuous (symQuadratureFeature f) := by
  rw [continuous_pi_iff]
  intro j
  cases j with
  | inl q =>
      cases q with
      | inl i => exact continuous_apply i
      | inr z =>
          induction z using Sym2.inductionOn with
          | mk i k => exact (continuous_apply i).mul (continuous_apply k)
  | inr _ => exact hf

def symMomentFeature {d : ℕ} (x : Space d) : SymQuadratureIndex d → ℝ
  | .inl (.inl i) => x i
  | .inl (.inr z) => Sym2.lift ⟨fun i j => x i * x j, fun i j => by ring⟩ z
  | .inr _ => 1

def momentConstantCoord {d : ℕ} : (SymQuadratureIndex d → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun v => v (.inr ())
  map_add' := by intro x y; rfl
  map_smul' := by intro a x; rfl

theorem momentConstantCoord_feature {d : ℕ} (x : Space d) :
    momentConstantCoord (symMomentFeature x) = 1 := rfl

theorem continuous_symMomentFeature {d : ℕ} :
    Continuous (symMomentFeature (d := d)) := by
  apply continuous_pi_iff.mpr
  intro j
  cases j with
  | inl q =>
      cases q with
      | inl i => exact continuous_apply i
      | inr z =>
          induction z using Sym2.inductionOn with
          | mk i k => exact (continuous_apply i).mul (continuous_apply k)
  | inr _ => exact continuous_const

theorem reduce_weights_with_linear_objective
    {ι E : Type*} [Fintype ι] [Nontrivial ι]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (v : ι → E) (F : ι → ℝ) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (L : E →ₗ[ℝ] ℝ) (hL : ∀ i, L (v i) = 1)
    (hcard : Module.finrank ℝ E < Fintype.card ι) :
    ∃ w' : ι → ℝ,
      (∀ i, 0 ≤ w' i) ∧ ∑ i, w' i = 1 ∧
      (∑ i, w' i • v i) = ∑ i, w i • v i ∧
      (∑ i, w' i * F i) ≥ ∑ i, w i * F i ∧
      ∃ i, w' i = 0 := by
  classical
  have hnot : ¬ LinearIndependent ℝ v := by
    intro hlin
    exact (not_le_of_gt hcard) hlin.fintype_card_le_finrank
  obtain ⟨c, hrel, hc⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have hcsum : ∑ i, c i = 0 := by
    have hh := congrArg L hrel
    simpa [map_sum, hL] using hh
  let slope : ℝ := ∑ i, c i * F i
  let a : ι → ℝ := if 0 ≤ slope then c else fun i => -c i
  have ha_sum : ∑ i, a i = 0 := by
    by_cases hs : 0 ≤ slope
    · simp [a, hs, hcsum]
    · simp [a, hs, hcsum]
  have ha_rel : ∑ i, a i • v i = 0 := by
    by_cases hs : 0 ≤ slope
    · simpa [a, hs] using hrel
    · simpa [a, hs] using congrArg (fun z : E => -z) hrel
  have ha_nonzero : ∃ i, a i ≠ 0 := by
    by_cases hs : 0 ≤ slope
    · simpa [a, hs] using hc
    · obtain ⟨i, hi⟩ := hc
      exact ⟨i, by simpa [a, hs] using neg_ne_zero.mpr hi⟩
  have ha_slope : 0 ≤ ∑ i, a i * F i := by
    by_cases hs : 0 ≤ slope
    · simp [a, hs, slope]
    · have hs' : slope < 0 := lt_of_not_ge hs
      have hsum : (∑ i, (-c i) * F i) = -slope := by
        dsimp [slope]
        simp_rw [neg_mul]
        rw [Finset.sum_neg_distrib]
      rw [show a = fun i => -c i from by simp [a, hs], hsum]
      linarith
  have hneg : ∃ i, a i < 0 := by
    by_contra hn
    push Not at hn
    have hall : ∀ i, 0 ≤ a i := hn
    have hz : ∀ i, a i = 0 := by
      have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hall i)).mp ha_sum
      exact fun i => hz' i (Finset.mem_univ i)
    obtain ⟨i, hi⟩ := ha_nonzero
    exact hi (hz i)
  let S : Finset ι := Finset.univ.filter fun i => a i < 0
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hneg
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let ratio : ι → ℝ := fun i => w i / (-a i)
  let T : Finset ℝ := S.image ratio
  have hT : T.Nonempty := hS.image ratio
  let eps : ℝ := T.min' hT
  have hepspos : 0 < eps := by
    obtain ⟨i, hi⟩ := hS
    have hmem : ratio i ∈ T := Finset.mem_image.mpr ⟨i, hi, rfl⟩
    have hminmem : eps ∈ T := Finset.min'_mem _ _
    obtain ⟨j, hj, heps⟩ := Finset.mem_image.mp hminmem
    have : 0 < ratio j := div_pos (hw j) (neg_pos.mpr (Finset.mem_filter.mp hj).2)
    rw [← heps]
    exact this
  have hepsle (i : ι) (hi : a i < 0) : eps ≤ ratio i := by
    apply Finset.min'_le
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  let w' : ι → ℝ := fun i => w i + eps * a i
  have hw' : ∀ i, 0 ≤ w' i := by
    intro i
    by_cases hi : a i < 0
    · have hratio := hepsle i hi
      have hden : 0 < -a i := neg_pos.mpr hi
      have hmul : eps * (-a i) ≤ w i := (le_div_iff₀ hden).mp hratio
      dsimp [w']
      nlinarith
    · have hpos : 0 ≤ a i := le_of_not_gt hi
      dsimp [w']
      nlinarith [hw i, hepspos, hpos]
  have hw'sum : ∑ i, w' i = 1 := by
    simp only [w', Finset.sum_add_distrib, ← Finset.mul_sum, ha_sum, mul_zero, hw1, add_zero]
  have hw'vec : (∑ i, w' i • v i) = ∑ i, w i • v i := by
    calc
      (∑ i, w' i • v i) = ∑ i, (w i • v i + eps • (a i • v i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [w', add_smul, mul_smul]
      _ = (∑ i, w i • v i) + eps • (∑ i, a i • v i) := by
        rw [Finset.sum_add_distrib, Finset.smul_sum]
      _ = ∑ i, w i • v i := by rw [ha_rel, smul_zero, add_zero]
  have hw'F : (∑ i, w' i * F i) ≥ ∑ i, w i * F i := by
    calc
      (∑ i, w' i * F i) = (∑ i, w i * F i) + eps * (∑ i, a i * F i) := by
        calc
          (∑ i, w' i * F i) = ∑ i, (w i * F i + eps * (a i * F i)) := by
            apply Finset.sum_congr rfl
            intro i hi
            simp [w', add_mul]
            ring
          _ = (∑ i, w i * F i) + ∑ i, eps * (a i * F i) := Finset.sum_add_distrib
          _ = (∑ i, w i * F i) + eps * (∑ i, a i * F i) := by rw [Finset.mul_sum]
      _ ≥ ∑ i, w i * F i := by
        exact le_add_of_nonneg_right (mul_nonneg hepspos.le ha_slope)
  refine ⟨w', hw', hw'sum, hw'vec, hw'F, ?_⟩
  have hepsmem : eps ∈ T := Finset.min'_mem _ _
  obtain ⟨j, hj, hepsEq⟩ := Finset.mem_image.mp hepsmem
  refine ⟨j, ?_⟩
  change w j + eps * a j = 0
  rw [← hepsEq]
  dsimp [ratio]
  have haj : a j ≠ 0 := ne_of_lt (Finset.mem_filter.mp hj).2
  field_simp [haj]
  ring


/-- One exact support reduction for the symmetric mass, mean, and raw second
moments, with a prescribed test objective. -/
theorem reduce_symmetric_moments_one_step
    {d : ℕ} {ι : Type*} [Fintype ι] [Nontrivial ι]
    (z : ι → Space d) (F : ι → ℝ) (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hcard : d + d * (d + 1) / 2 + 1 < Fintype.card ι) :
    ∃ p' : ι → ℝ,
      (∀ i, 0 ≤ p' i) ∧ ∑ i, p' i = 1 ∧
      (∑ i, p' i • symMomentFeature (d := d) (z i)) =
        ∑ i, p i • symMomentFeature (d := d) (z i) ∧
      (∑ i, p' i * F i) ≥ ∑ i, p i * F i ∧ ∃ i, p' i = 0 := by
  classical
  let E := SymQuadratureIndex d → ℝ
  let v : ι → E := fun i => symMomentFeature (z i)
  have hdim : Module.finrank ℝ E = Fintype.card (SymQuadratureIndex d) := by
    simp [E]
  have hdim' : Module.finrank ℝ E = d + d * (d + 1) / 2 + 1 := by
    rw [hdim, symQuadratureIndex_card_formula]
  have hlarge : Module.finrank ℝ E < Fintype.card ι := by omega
  obtain ⟨p',hp',hp1',hvec,hF,hzero⟩ := reduce_weights_with_linear_objective
    v F p hp hp1 momentConstantCoord
    (fun i => momentConstantCoord_feature (z i)) hlarge
  exact ⟨p',hp',hp1',hvec,hF,hzero⟩
end
end Landau.Sharp
