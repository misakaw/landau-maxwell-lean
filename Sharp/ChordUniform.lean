module
public import Sharp.ChordQuadratic
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

variable {α : Type*} {F : ℕ → α → Space d → ℝ} {A : ℕ → Avg α}

theorem Avg.abs_le_average (A : Avg α) (f : α → ℝ) :
    |A f| ≤ A (fun x => |f x|) := by
  have hn := A.mono (f := fun x => -1*f x) (g := fun x => |f x|) fun x => by
    simpa only [neg_one_mul] using neg_le_abs (f x)
  rw [A.mul,neg_one_mul] at hn
  exact abs_le.mpr ⟨neg_le.mp hn,A.mono fun x => le_abs_self _⟩

theorem QForm.polarization_cap {f : Space d → ℝ} (hf : QForm f)
    (p : Space d) {B : ℝ} (hb : ∀ i, |p i| ≤ B) :
    |f p| ≤ ∑ i, ∑ j, B^2*(|f (e i+e j)|+|f (e i)|+|f (e j)|)/2 := by
  rw [hf.expand p]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [polarization,← mul_div_assoc,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_mul,abs_mul]
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (sq_nonneg _)
  · rw [sq]
    exact mul_le_mul (hb i) (hb j) (abs_nonneg _) ((abs_nonneg _).trans (hb i))
  exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)

/-- Finite-dimensional polarization controls covectors depending on the
entire history, even if the histories vary with the mesh. -/
theorem arbitrary_projection
    (hQ : ∀ n w, QForm (F n w))
    (hF : ∀ p, Tendsto (fun n => A n fun w => |F n w p|) refineNat (𝓝 0))
    {P : ℕ → α → Space d} {B : ℝ} (hP : ∀ n w i, |P n w i| ≤ B) :
    Tendsto (fun n => A n fun w => F n w (P n w)) refineNat (𝓝 0) := by
  let H := fun (i j : Fin d) n => B^2*((A n fun w => |F n w (e i+e j)|) +
    (A n fun w => |F n w (e i)|) + (A n fun w => |F n w (e j)|))/2
  have hl (i j : Fin d) : Tendsto (H i j) refineNat (𝓝 0) := by
    simpa only [H,add_zero,mul_zero,zero_div] using
      ((((hF (e i+e j)).add (hF (e i))).add (hF (e j))).const_mul (B^2)).div_const 2
  have hs : Tendsto (fun n => ∑ i, ∑ j, H i j n) refineNat (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ (fun i _ =>
      tendsto_finsetSum Finset.univ (fun j _ => hl i j))
    simpa only [Finset.sum_const_zero] using h
  apply squeeze_zero_norm' _ hs
  refine Eventually.of_forall fun n => ?_
  rw [Real.norm_eq_abs]
  refine ((A n).abs_le_average _).trans ?_
  refine ((A n).mono fun w => (hQ n w).polarization_cap _ (hP n w)).trans_eq ?_
  simp only [Avg.sum,Avg.div,Avg.mul,Avg.add,H]

#print axioms arbitrary_projection

end Chord

end
end Landau.Sharp
