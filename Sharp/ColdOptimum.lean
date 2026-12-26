module
public import Sharp.ExtremeCost
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

/-- Equality holds for the abstract constraints at one distinguished coordinate.
This construction only addresses those constraints and does not assert that an
actual physical state realizes the extremizer. -/
theorem cold_optimum {d : ℕ} {f R : ℝ} (hd : 2 ≤ d) (hr : 0 ≤ R) (hr' : R < 1)
    (hf : 0 < f) (hu : f ≤ 1-R) :
    ∃ T I : Fin d → ℝ, (∀ i, 0 ≤ T i) ∧ ∑ i, T i = (d:ℝ) ∧
      (∀ i, 1/(1-R+R*T i) ≤ I i) ∧ (∀ i, f*I i ≤ 1) ∧
      (∑ i, (3*T i-5/2)*I i) =
        order d * ((3+1/(2*order d))/f - 5/2/(1-R)) := by
  let e : Fin d := ⟨0, by omega⟩
  let T : Fin d → ℝ := fun i => if i = e then (d:ℝ) else 0
  let I : Fin d → ℝ := fun i => if i = e then 1/f else 1/(1-R)
  have hq : 0 < order d := order_pos hd
  have hden : 0 < 1-R := by linarith
  have hdval : 0 ≤ (d:ℝ) := by positivity
  have hT : ∀ i, 0 ≤ T i := by
    intro i
    by_cases hi : i = e <;> simp [T, hi, hdval]
  have hsumT : ∑ i, T i = (d:ℝ) := by
    simp [T, e]
  have hIlo : ∀ i, 1/(1-R+R*T i) ≤ I i := by
    intro i
    by_cases hi : i = e
    · subst i
      have hD : 0 < 1-R+R*(d:ℝ) := by positivity
      have hfD : f ≤ 1-R+R*(d:ℝ) := by nlinarith [hr, hu, hd]
      simpa [T, I, one_div] using (one_div_le_one_div_of_le hf hfD)
    · simp [T, I, hi]
  have hIup : ∀ i, f*I i ≤ 1 := by
    intro i
    by_cases hi : i = e
    · subst i
      simp [I, hf.ne']
    · have htmp : f/(1-R) ≤ 1 := (div_le_one hden).2 hu
      simpa [I, hi, div_eq_mul_inv, mul_comm] using htmp
  have hsum : ∑ i, (3*T i-5/2)*I i =
      order d * ((3+1/(2*order d))/f - 5/2/(1-R)) := by
    have he : (3*T e-5/2)*I e = (3*(d:ℝ)-5/2)/f := by simp [T, I]; ring
    have hrest : ∀ i ∈ Finset.univ.erase e,
        (3*T i-5/2)*I i = -5/2/(1-R) := by
      intro i hi
      have hne : i ≠ e := Finset.ne_of_mem_erase hi
      simp [T, I, hne, div_eq_mul_inv]
    rw [← Finset.add_sum_erase Finset.univ (fun i => (3*T i-5/2)*I i)
      (Finset.mem_univ e), he]
    rw [Finset.sum_congr rfl hrest]
    simp only [Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ, Fintype.card_fin]
    have hd1 : 1 ≤ d := by omega
    rw [Nat.cast_sub hd1]
    have hD : (d:ℝ)-1 ≠ 0 := by have := hq; linarith [show order d = (d:ℝ)-1 by rfl]
    rw [show order d = (d:ℝ)-1 by rfl]
    field_simp [hD, hf.ne', hden.ne']
    ring
  exact ⟨T, I, hT, hsumT, hIlo, hIup, hsum⟩

end
end Landau.Sharp
