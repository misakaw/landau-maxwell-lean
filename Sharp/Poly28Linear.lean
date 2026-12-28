module
public import Sharp.Poly28Space
public import Mathlib.Analysis.ODE.ExistUnique
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

open scoped NNReal
open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ}

/-- Local backward solution with a uniform time increment, independent
of the terminal vector. The radius of the Picard ball scales with the data. -/
theorem affine_segment (A : ℝ → E →L[ℝ] E) (hc : ContinuousOn A (Icc 0 T))
    (B : ℝ → E) (hb' : ContinuousOn B (Icc 0 T)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → b-a ≤ δ →
      ∀ x : E, ∃ F : ℝ → E, F b = x ∧
        ∀ t ∈ Icc a b, HasDerivWithinAt F (A t (F t) + B t) (Icc a b) t := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hb'
  let K : ℝ≥0 := Real.toNNReal (max M N)
  have hk : 0 ≤ (K:ℝ) := K.coe_nonneg
  refine ⟨1/(3*(K:ℝ)+1),by positivity,?_⟩
  intro a b ha hab hb hd x
  have sub := Icc_subset_Icc ha hb
  have hA (t) (ht : t ∈ Icc a b) : ‖A t‖ ≤ (K:ℝ) :=
    (hM t (sub ht)).trans ((le_max_left _ N).trans (Real.le_coe_toNNReal _))
  have hB (t) (ht : t ∈ Icc a b) : ‖B t‖ ≤ (K:ℝ) :=
    (hN t (sub ht)).trans ((le_max_right M _).trans (Real.le_coe_toNNReal _))
  let r : ℝ≥0 := ‖x‖₊ + 1
  have hr : 0 ≤ (r:ℝ) := r.coe_nonneg
  have hr1 : 1 ≤ (r:ℝ) := by simp [r]
  let t₀ : Icc a b := ⟨b,hab,le_rfl⟩
  have hp : IsPicardLindelof (fun t v => A t v + B t) t₀ 0 (2*r) r (K*(3*r)) K := by
    constructor
    · intro t ht y _ z _
      simpa only [edist_add_right] using
        (((A t).lipschitzWith.weaken (show ‖A t‖₊ ≤ K from hA t ht)) y z)
    · intro y _
      exact ((hc.mono sub).clm_apply continuousOn_const).add (hb'.mono sub)
    · intro t ht y hy
      have hu := mem_closedBall_zero_iff.mp hy
      have hn := ((A t).le_opNorm y).trans (mul_le_mul (hA t ht) hu (norm_nonneg _) hk)
      refine (norm_add_le _ _).trans ?_
      push_cast at hn ⊢
      nlinarith only [hn,hB t ht,mul_le_mul_of_nonneg_left hr1 hk]
    · change ((K * (3*r):ℝ≥0):ℝ) * max (b-b) (b-a) ≤ ((2*r:ℝ≥0):ℝ) - (r:ℝ)
      rw [sub_self,max_eq_right (sub_nonneg.mpr hab)]
      push_cast
      have he := (le_div_iff₀ (by positivity : 0 < 3*(K:ℝ)+1)).mp hd
      nlinarith only [hr,mul_le_mul_of_nonneg_right he hr,
        mul_nonneg (sub_nonneg.mpr hab) hr]
  have hx : x ∈ closedBall (0:E) (r:ℝ) := mem_closedBall_zero_iff.mpr (by simp [r])
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt hx

/-- A uniform local implication covers the full time interval. -/
theorem segment_induction {δ : ℝ} (ht : 0 ≤ T) (hδ : 0 < δ)
    (P : ℝ → Prop) (hz : P 0)
    (step : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → b-a ≤ δ → P a → P b) : P T := by
  have hh (n : ℕ) : ∀ b ∈ Icc (0:ℝ) T, b ≤ n*δ → P b := by
    induction n with
    | zero =>
      intro b hb he
      rw [Nat.cast_zero,zero_mul] at he
      rwa [le_antisymm he hb.1]
    | succ n ih =>
      intro b hb he
      rw [Nat.cast_succ,add_mul,one_mul] at he
      exact step (max 0 (b-δ)) b (le_max_left _ _)
        (max_le hb.1 (by linarith)) hb.2 (by linarith [le_max_right 0 (b-δ)])
        (ih _ ⟨le_max_left _ _,max_le ht (by linarith [hb.2])⟩
          (max_le (by positivity) (by linarith)))
  obtain ⟨n,hn⟩ := exists_nat_gt (T/δ)
  exact hh n _ ⟨ht,le_rfl⟩ ((div_lt_iff₀ hδ).mp hn).le

#print axioms affine_segment
#print axioms segment_induction

end Dual

end
end Landau.Sharp
