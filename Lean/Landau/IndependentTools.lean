module

public import Mathlib.Probability.Independence.Basic

@[expose] public section

/-! A finite-family independence criterion for variables that are independent of their prefixes. -/

namespace Landau.Velocity.Walk
open MeasureTheory ProbabilityTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000


theorem iIndepFun_of_prefix_indep {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (X : Fin n → Ω → β)
    (h : ∀ i : Fin n,
      IndepFun (X i) (fun w (j : {j : Fin n // j < i}) => X j.1 w) P) :
    iIndepFun X P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let p := fun T : Finset (Fin n) =>
    ∀ (hT : ∀ i, i ∈ T → MeasurableSet (sets i)),
      P (⋂ i ∈ T, X i ⁻¹' sets i) = ∏ i ∈ T, P (X i ⁻¹' sets i)
  have hp : p S := by
    change ∀ (hT : ∀ i, i ∈ S → MeasurableSet (sets i)),
      P (⋂ i ∈ S, X i ⁻¹' sets i) = ∏ i ∈ S, P (X i ⁻¹' sets i)
    refine Finset.strongInductionOn S ?_
    intro T ih hT
    by_cases hS : T.Nonempty
    · let i : Fin n := T.max' hS
      have hi : i ∈ T := Finset.max'_mem T hS
      let S' := T.erase i
      have hS' : S' ⊂ T := Finset.erase_ssubset (Finset.max'_mem T hS)
      let J := {j : Fin n // j < i}
      let Y : Ω → J → β := fun w j => X j.1 w
      let A : Set (J → β) := {y | ∀ j : J, j.1 ∈ S' → y j ∈ sets j.1}
      have hA : MeasurableSet A := by
        change MeasurableSet {y : J → β | ∀ j : J, j.1 ∈ S' → y j ∈ sets j.1}
        rw [show {y : J → β | ∀ j : J, j.1 ∈ S' → y j ∈ sets j.1} =
          ⋂ j : J, if j.1 ∈ S' then (Function.eval j ⁻¹' sets j.1) else Set.univ by
            ext y
            simp [Set.mem_iInter]]
        exact MeasurableSet.iInter fun j => by
          by_cases hj : j.1 ∈ S'
          · simp only [hj]
            exact measurable_pi_apply j (hT j.1 (Finset.mem_of_mem_erase hj))
          · simp [hj]
      have hInd := h i
      have hFact :
          (X i ⁻¹' sets i) ∩ (Y ⁻¹' A) = ⋂ j ∈ T, X j ⁻¹' sets j := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
        constructor
        · rintro ⟨hcur, hprev⟩ j hjT
          by_cases hji : j = i
          · simpa [hji] using hcur
          · have hj' : j ∈ S' := Finset.mem_erase.mpr ⟨hji, hjT⟩
            have hjle : j ≤ i := Finset.le_max' T j hjT
            have hjlt : j < i := lt_of_le_of_ne hjle hji
            exact hprev ⟨j, hjlt⟩ hj'
        · intro hall
          constructor
          · exact hall i hi
          · intro j hj'
            exact hall j (Finset.mem_of_mem_erase hj')
      have hPrev : Y ⁻¹' A = ⋂ j ∈ S', X j ⁻¹' sets j := by
        ext w
        simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, Y, Set.mem_iInter]
        change (∀ j : J, j.1 ∈ S' → X j.1 w ∈ sets j.1) ↔
          (∀ j ∈ S', X j w ∈ sets j)
        constructor
        · intro hall j hj
          have hjT : j ∈ T := Finset.mem_of_mem_erase hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hjle : j ≤ i := Finset.le_max' T j hjT
          exact hall ⟨j, lt_of_le_of_ne hjle hji⟩ hj
        · intro hall j hj
          exact hall j.1 hj
      rw [← hFact, hInd.measure_inter_preimage_eq_mul (sets i) A (hT i hi) hA]
      rw [hPrev, ih S' hS' (fun j hj => hT j (Finset.mem_of_mem_erase hj))]
      calc
        P (X i ⁻¹' sets i) * ∏ j ∈ S', P (X j ⁻¹' sets j) =
            (∏ j ∈ S', P (X j ⁻¹' sets j)) * P (X i ⁻¹' sets i) := by ring
        _ = ∏ j ∈ T, P (X j ⁻¹' sets j) := Finset.prod_erase_mul T _ hi
    · simp [Finset.not_nonempty_iff_eq_empty.mp hS]
  exact hp hsets

end
end Landau.Velocity.Walk
