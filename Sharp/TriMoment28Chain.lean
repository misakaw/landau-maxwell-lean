module
public import Sharp.TriMoment28Control
public import Mathlib.Analysis.SpecialFunctions.Exp
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

variable {J : Scheme} {M : Model ι}
variable {N : ℕ} {P : ℕ → Average} {Q : ℕ → ℝ} {C ε δ U V : ℝ}

/-- At most N steps with each damping loss at most 1/N. The grid
and the terminal damping are free to vary with N. -/
structure Chain (J : Scheme) (M : Model ι) (N : ℕ) (P : ℕ → Average) (Q : ℕ → ℝ) : Prop where
  pos : 0 < N
  start : P 0 = (Average.start M.seed)
  base : Q 0 = 1
  advance : ∀ i, i < N → Q i ∈ Icc (0:ℝ) 1 ∧
    ∃ h ∈ Icc (0:ℝ) (1/N), ∃ e, e^2=h*factor h ∧ Q (i+1)=Q i*(1-h) ∧
      P (i+1)=(P i).next J M.mode (Q i) h e

theorem Stable.enlarge {p : Average} (hh : Stable M ε U q p) (h : U ≤ V) : Stable M ε V q p :=
  fun i => (hh i).trans (sub_le_sub h le_rfl)

theorem Stable.start (M : Model ι) (ε : ℝ) :
    Stable M ε (cost (Average.start M.seed) ε) 1 (Average.start M.seed) := by
  intro i
  rw [sub_self,M.initial]
  change |mono (lift (initial M.seed)) (M.indices i) - mono (startState M.seed) (M.indices i)| ≤ 0
  rw [initial_eq _ _ (M.range i),sub_self,abs_zero]

theorem mesh_le (hn : 0 < N) : (1:ℝ)/N ≤ 1 := by
  have hz : (1:ℝ) ≤ N := by exact_mod_cast hn
  exact div_le_one_of_le₀ hz (by positivity)

variable [Fintype ι] [Nonempty ι]

theorem Chain.grow (hh : Chain J M N P Q) (hc : 0 ≤ C) (hg : GrowthBound J M.mode C)
    (he : 0 < ε) (hm : ∀ h ∈ Icc (0:ℝ) (1/N), J.Consistent M ε h) :
    ∀ i ≤ N, Stable M ε
      (Real.exp ((1+size M+C)*(i:ℝ)/N)*cost (Average.start M.seed) ε) (Q i) (P i) := by
  intro i
  induction i with
  | zero =>
    intro _
    simpa only [Nat.cast_zero,mul_zero,zero_div,Real.exp_zero,one_mul,hh.start,hh.base]
      using Stable.start M ε
  | succ i ih =>
    intro hi
    have ilt : i < N := hi
    obtain ⟨hq,h,hh',e,heq,hQ,hP⟩ := hh.advance i ilt
    have hsub : h ∈ Icc (0:ℝ) 1 := ⟨hh'.1,hh'.2.trans (mesh_le hh.pos)⟩
    have h0 := ih ilt.le
    have hv := h0.advance hg hc he.le hq hsub (hm _ hh') heq
    rw [hP,hQ]
    apply hv.enlarge
    have hu : 0 ≤ 1+size M+C := by linarith [(size_nonneg M)]
    have h' : 1+(1+size M+C)*h ≤ Real.exp ((1+size M+C)*(1/N)) := by
      linarith only [mul_le_mul_of_nonneg_left hh'.2 hu,
        Real.add_one_le_exp ((1+size M+C)*(1/N))]
    rw [← mul_assoc,Nat.cast_succ]
    apply mul_le_mul_of_nonneg_right _ (cost_nonneg _ he.le)
    apply le_trans (mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))

theorem Chain.error (hh : Chain J M N P Q) (hc : 0 ≤ C) (hg : GrowthBound J M.mode C)
    (he : 0 < ε) (hm : ∀ h ∈ Icc (0:ℝ) (1/N), J.Consistent M ε h) (i : ι) :
    |(P N).moments M i - M.table.sol (Q N) i| ≤
      Real.exp (1+size M+C)*cost (Average.start M.seed) ε := by
  have h := hh.grow hc hg he hm N le_rfl
  rw [mul_div_cancel_right₀ _ (show (N:ℝ) ≠ 0 by exact_mod_cast hh.pos.ne')] at h
  exact h.le he.le i

#print axioms Chain.error

end
end Landau.Sharp.TriMoment
