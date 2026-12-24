module

public import Landau.SignalIncrement
public import Landau.ItoSums

@[expose] public section

/-! Passing from the ordered-pair noise used for the random walk to
d Cartesian Brownian motions and a single Brownian motion for each i < j. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


abbrev Edge (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}
abbrev Axis (d : ℕ) := Fin d ⊕ Edge d

theorem pair_sum {E : Type*} [AddCommMonoid E] (F : Fin d × Fin d → E)
    (h : ∀ i, F (i,i) = 0) :
    ∑ p, F p = ∑ p : Edge d, (F p.1 + F p.1.swap) := by
  let G (p : Fin d × Fin d) := if p.1 < p.2 then F p + F p.swap else 0
  have he : ∑ p, G p = ∑ p : Edge d, (F p.1 + F p.1.swap) := by
    unfold G
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (p := fun p : Fin d × Fin d => p.1 < p.2) (by simp)
      (fun p => F p + F p.swap)
  rw [← he]
  let H (p : Fin d × Fin d) := if p.1 < p.2 then F p else 0
  let K (p : Fin d × Fin d) := if p.2 < p.1 then F p else 0
  have h₁ (p) : F p = H p + K p := by
    rcases p with ⟨i,j⟩
    rcases lt_trichotomy i j with hij|rfl|hij
    · simp [H,K,hij,not_lt.mpr hij.le]
    · simp [H,K,h]
    · simp [H,K,hij,not_lt.mpr hij.le]
  have h₂ (p) : G p = H p + K p.swap := by
    simp only [G,H,K,Prod.fst_swap,Prod.snd_swap]
    split <;> simp
  have h₃ : ∑ p, K p = ∑ p : Fin d × Fin d, K p.swap :=
    Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun p => by simp)
  exact (Fintype.sum_congr _ _ h₁).trans (by
    simp only [h₂,Finset.sum_add_distrib,h₃])

def load (u : Axis d → ℝ) : Load d
  | .inl i => Real.sqrt (count d) * u (.inl i)
  | .inr (i,j) =>
    if h : i < j then Real.sqrt (count d / 2) * u (.inr ⟨(i,j),h⟩)
    else if h : j < i then -(Real.sqrt (count d / 2) * u (.inr ⟨(j,i),h⟩)) else 0

theorem load_up (u : Axis d → ℝ) (p : Edge d) :
    load u (.inr p.1) = Real.sqrt (count d / 2) * u (.inr p) := by
  obtain ⟨⟨i,j⟩,h⟩ := p
  simp only [load,h,dite_eq_left]

theorem load_down (u : Axis d → ℝ) (p : Edge d) :
    load u (.inr p.1.swap) = -(Real.sqrt (count d / 2) * u (.inr p)) := by
  obtain ⟨⟨i,j⟩,h⟩ := p
  change i < j at h
  simp [load,h,not_lt.mpr h.le]

theorem load_diagonal (u : Axis d → ℝ) (i : Fin d) : load u (.inr (i,i)) = 0 := by
  simp [load]

theorem load_norm [NeZero d] (u : Axis d → ℝ) :
    uniform (fun a => load u a ^ 2) = ∑ i, u i ^ 2 := by
  have hp := count_pos d
  have he : ∑ a, load u a ^ 2 = count d * ∑ i, u i ^ 2 := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,pair_sum
      (fun p => load u (.inr p) ^ 2) (fun i => by rw [load_diagonal]; norm_num),
      mul_add,Finset.mul_sum,Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by
        rw [load,mul_pow,Real.sq_sqrt hp.le]
    · exact Finset.sum_congr rfl fun p _ => by
        rw [load_up,load_down,neg_sq,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ count d/2)]
        ring
  rw [uniform,he]
  exact inv_mul_cancel_left₀ hp.ne' _

def oriented (W : Channel d → ℝ) : Axis d → ℝ
  | .inl i => Real.sqrt (count d) * W (.inl i)
  | .inr p => Real.sqrt (count d / 2) * (W (.inr p.1) - W (.inr p.1.swap))

theorem load_eval (u : Axis d → ℝ) (W : Channel d → ℝ) :
    ∑ a, load u a * W a = ∑ i, u i * oriented W i := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,pair_sum
    (fun p => load u (.inr p) * W (.inr p)) (fun i => by rw [load_diagonal,zero_mul])]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [load,oriented]; ring
  · exact Finset.sum_congr rfl fun p _ => by rw [load_up,load_down,oriented]; ring

theorem oriented_sub (W V : Channel d → ℝ) (i : Axis d) :
    oriented (fun a => W a - V a) i = oriented W i - oriented V i := by
  cases i <;> simp only [oriented] <;> ring

end
end Landau.Velocity.Walk
