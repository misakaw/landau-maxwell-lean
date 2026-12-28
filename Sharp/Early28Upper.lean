module
public import Sharp.Early28Edges
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Early
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T : ℝ}

variable {ρ : ℕ → Measure (Space 3)} {τ σ : ℕ → ℝ}

theorem hot_due (h : Narrow ρ k τ) (u : Slice τ σ a) (v : Slopes ρ k τ σ a) :
    Tendsto (fun n => due (ρ n) k (σ n) k / (τ n)^3) atTop (𝓝 (a^3/6)) := by
  obtain ⟨i,j,hi,hj,he⟩ := pair k
  have hh := (hot_burn h u v).add ((hot_edge h u v hi).add (hot_edge h u v hj))
  rw [show a^3/12+(a^3/24+a^3/24) = a^3/6 by ring] at hh
  refine hh.congr' ?_
  filter_upwards with n
  rw [due_eq (h.standard n) (u.pos n),hot_turn hi hj he,hot_gap,add_zero,add_div,add_div]

theorem cold_parts (h : Narrow ρ k τ) (u : Slice τ σ a) (v : Slopes ρ k τ σ a)
    (hi : i ≠ k) (hj : j ≠ k) (he : i ≠ j) :
    Tendsto (fun n => (burn (ρ n) k (σ n) i+turn (ρ n) k (σ n) i)/(τ n)^2)
      atTop (𝓝 (111/8*a^2)) := by
  have hh := (cold_burn h u v hi).add ((cold_edge h u v hi).add (other_edge h u v hi hj))
  rw [show 3/16*a^2+(219/16*a^2+0) = 111/8*a^2 by ring] at hh
  refine hh.congr' ?_
  filter_upwards with n
  rw [cold_turn hi hj he,add_div,add_div]

theorem cold_due (h : Narrow ρ k τ) (u : Slice τ σ a) (v : Slopes ρ k τ σ a)
    (hi : i ≠ k) (hj : j ≠ k) (he : i ≠ j) :
    Tendsto (fun n => (due (ρ n) k (σ n) i + due (ρ n) k (σ n) j)/(τ n)^2)
      atTop (𝓝 (111/4*a^2)) := by
  have ha := ((cold_parts h u v hi hj he).add (cold_parts h u v hj hi he.symm)).add
    ((u.cOne h.time).mul (pair_miss h u v hi hj))
  rw [show 111/8*a^2+111/8*a^2+1*0 = 111/4*a^2 by ring] at ha
  refine ha.congr' ?_
  filter_upwards with n
  have hh := h.standard n
  have hp := u.pos n
  rw [due_eq hh hp k i,due_eq hh hp k j,← mul_div_assoc,← pair_gap hi hj he hh hp]
  ring

theorem fits (h : Narrow ρ k τ) (u : Slice τ σ a) (v : Slopes ρ k τ σ a) :
    ∀ᶠ n in atTop, Fits k (τ n) (σ n) (due (ρ n) k (σ n)) := by
  have hh := (hot_due h u v).eventually_lt
    (((u.limit.pow 3).div_const 6).add_const (1/100:ℝ)) (by linarith)
  have hc : ∀ᶠ n in atTop, ∀ i j, i ≠ k → j ≠ k → i ≠ j →
      due (ρ n) k (σ n) i+due (ρ n) k (σ n) j ≤ 111/4*(σ n)^2 + (τ n)^2/25 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases he : i ≠ k ∧ j ≠ k ∧ i ≠ j
    · obtain ⟨hi,hj,he⟩ := he
      have hl := (cold_due h u v hi hj he).eventually_lt
        (((u.limit.pow 2).const_mul (111/4:ℝ)).add_const (1/25:ℝ)) (by linarith)
      filter_upwards [hl] with n hn
      intro _ _ _
      have ht := h.pos n
      field_simp at hn
      linarith only [hn]
    exact Eventually.of_forall fun n hi hj he' => (he ⟨hi,hj,he'⟩).elim
  filter_upwards [hh,hc] with n hn hu
  refine ⟨?_,hu⟩
  have ht := h.pos n
  field_simp at hn
  linarith only [hn]

#print axioms hot_due
#print axioms cold_due
#print axioms fits

end Early

end Dual

end
end Landau.Sharp
