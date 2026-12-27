module
public import Sharp.ChordTaylor
public import Sharp.ChordCost
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

variable {f : Space d → ℝ} {p : Space d → Space d} {K : ℝ}

theorem sign_cost (hr : Remainder f p K) (hK : 0 ≤ K) (hh : 0 < h)
    {M : Space d} (hM : ∀ i, 0 ≤ M i) (hU : ∀ i, M i ≤ 2)
    (a : Event d) (A : Avg (Space d)) :
    (1-Real.sqrt h)*input M h a (projection (A.bind (kick M h a)) p) ≤
      (A (oddTest M h a f))^2 + (8*count d*K)^2*h*Real.sqrt h := by
  rw [input_formula hM hh.le,projection_pair]
  apply young_sign hh
  change |A _ - A (fun x => kick M h a x (fun y => pairV (p y) (shift M h a)))| ≤ _
  rw [← A.sub]
  refine A.abs fun x => ?_
  exact (hr.sign (turn h a x) (shift M h a)).trans
    ((mul_le_mul_of_nonneg_left (shift_bound hU hh.le a)
      (show 0 ≤ 2*K by positivity)).trans_eq (by ring))

def loss (d : ℕ) (h K : ℝ) (k : ℕ) :=
  (k:ℝ) * (8*count d*K*gain d h ^ k)^2 * h * Real.sqrt h

theorem loss_step (hd : 2 ≤ d) (hh : 0 < h) (K : ℝ) (k : ℕ) :
    loss d h (K*gain d h) k + (8*count d*K)^2*h*Real.sqrt h ≤
      loss d h K (k+1) := by
  have hu := mul_le_mul_of_nonneg_left
    (one_le_pow₀ (gain_ge hd hh.le) (n := k+1) |> fun hi =>
      one_le_pow₀ hi (n := 2))
    (show 0 ≤ (8*count d*K)^2*h*Real.sqrt h by positivity)
  unfold loss
  rw [Nat.cast_succ]
  rw [pow_succ (gain d h)] at hu ⊢
  linarith only [hu]

theorem sign_bessel (hd : 2 ≤ d) (hh : 0 < h) (hle : h ≤ 1)
    {M : ℝ → Space d} (hm : ∀ s, 0 ≤ s → ∀ i, 0 ≤ M s i)
    (hu : ∀ s, 0 ≤ s → ∀ i, M s i ≤ 2) (z : Space d) (w : History d)
    (hr : Remainder f p K) (hK : 0 ≤ K) :
    (1-Real.sqrt h) * energyOf M h w (projection (cond M h z w) p) ≤
      cond M h z w (fun x => (f x)^2) + loss d h K w.length := by
  induction w generalizing f p K with
  | nil =>
    change (1-Real.sqrt h)*0 ≤ f z ^ 2 + loss d h K 0
    simp only [loss,Nat.cast_zero,zero_mul,mul_zero,add_zero]
    exact sq_nonneg _
  | cons a w ih =>
    let m := M (w.length*h)
    let A := cond M h z w
    have hx := ih (hr.move hK hd hh.le hle m a)
      (mul_nonneg hK (zero_le_one.trans (gain_ge hd hh.le)))
    rw [projection_dual] at hx
    have ht : 0 ≤ (w.length:ℝ)*h := by positivity
    have hy := sign_cost hr hK hh (hm _ ht) (hu _ ht) a A
    have hs := conditional_square m h a f A
    rw [energyOf,List.length_cons,mul_add]
    change (1-Real.sqrt h)*energyOf M h w (dual h a (projection (A.bind (kick m h a)) p)) +
      (1-Real.sqrt h)*input m h a (projection (A.bind (kick m h a)) p) ≤
      A.bind (kick m h a) (fun x => f x^2) + loss d h K (w.length+1)
    exact (add_le_add hx hy).trans (by
      dsimp only [A,m] at *
      linarith only [hs,loss_step hd hh K w.length])

#print axioms sign_bessel

end Chord

end
end Landau.Sharp
