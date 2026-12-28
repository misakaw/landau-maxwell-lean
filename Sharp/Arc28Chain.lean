module
public import Sharp.Arc28Control
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


variable {N : ℕ} {P : ℕ → Average} {Q : ℕ → ℝ} {C ε δ U V : ℝ}

/-- At most N steps with each damping loss at most 1/N. The grid
and the terminal damping are free to vary with N. -/
structure Chain (N : ℕ) (P : ℕ → Average) (Q : ℕ → ℝ) : Prop where
  pos : 0 < N
  start : P 0 = Average.start
  base : Q 0 = 1
  advance : ∀ i, i < N → Q i ∈ Icc (0:ℝ) 1 ∧
    ∃ h ∈ Icc (0:ℝ) (1/N), ∃ e, e^2=h*(2-h) ∧ Q (i+1)=Q i*(1-h) ∧
      P (i+1)=(P i).next (Q i) h e

theorem Stable.enlarge {p : Average} (hh : Stable ε U q p) (h : U ≤ V) : Stable ε V q p :=
  fun i => (hh i).trans (sub_le_sub h le_rfl)

theorem Stable.start (ε : ℝ) :
    Stable ε (cost Average.start ε) 1 Average.start := by
  intro i
  rw [sub_self,starts]
  change |features initial i-features initial i| ≤ 0
  simp

theorem mesh_le (hn : 0 < N) : (1:ℝ)/N ≤ 1 := by
  have hz : (1:ℝ) ≤ N := by exact_mod_cast hn
  exact div_le_one_of_le₀ hz (by positivity)

theorem Chain.grow (hh : Chain N P Q) (hc : 0 ≤ C) (hg : GrowthBound C)
    (he : 0 < ε) (hm : ∀ h ∈ Icc (0:ℝ) (1/N), Consistent ε h) :
    ∀ i ≤ N, Stable ε
      (Real.exp ((1+size+C)*(i:ℝ)/N)*cost Average.start ε) (Q i) (P i) := by
  intro i
  induction i with
  | zero =>
    intro _
    simpa only [Nat.cast_zero,mul_zero,zero_div,Real.exp_zero,one_mul,hh.start,hh.base]
      using Stable.start ε
  | succ i ih =>
    intro hi
    have ilt : i < N := hi
    obtain ⟨hq,h,hh',e,heq,hQ,hP⟩ := hh.advance i ilt
    have hsub : h ∈ Icc (0:ℝ) 1 := ⟨hh'.1,hh'.2.trans (mesh_le hh.pos)⟩
    have h0 := ih ilt.le
    have hv := h0.advance hg hc he.le hq hsub (hm _ hh') heq
    rw [hP,hQ]
    apply hv.enlarge
    have hu : 0 ≤ 1+size+C := by linarith [size_nonneg]
    have h' : 1+(1+size+C)*h ≤ Real.exp ((1+size+C)*(1/N)) := by
      linarith only [mul_le_mul_of_nonneg_left hh'.2 hu,
        Real.add_one_le_exp ((1+size+C)*(1/N))]
    rw [← mul_assoc,Nat.cast_succ]
    apply mul_le_mul_of_nonneg_right _ (cost_nonneg _ he.le)
    apply le_trans (mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))

theorem Chain.error (hh : Chain N P Q) (hc : 0 ≤ C) (hg : GrowthBound C)
    (he : 0 < ε) (hm : ∀ h ∈ Icc (0:ℝ) (1/N), Consistent ε h) (i : Key) :
    |(P N).moments i - solution (Q N) i| ≤
      Real.exp (1+size+C)*cost Average.start ε := by
  have h := hh.grow hc hg he hm N le_rfl
  rw [mul_div_cancel_right₀ _ (show (N:ℝ) ≠ 0 by exact_mod_cast hh.pos.ne')] at h
  exact h.le he.le i

#print axioms Chain.error

end Arc

end
end Landau.Sharp
