module
public import Sharp.AlignJump28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Align

open Landau.Dynamics Landau.Velocity.Atom

variable {P : Space d ≃L[ℝ] Space d} {j : Fin d} {x y w : Space d} {c z u v : ℝ}

variable {K : ℝ} {M : ℝ → Fin d → ℝ} (hM : ∀ i, Continuous (fun u => M u i))

variable [NeZero d]

def sampleError (P : Space d ≃L[ℝ] Space d)
    (M : ℝ → Fin d → ℝ) (hM : ∀ i, Continuous (fun u => M u i))
    (s : ℝ) (x y : Space d) (k : ℕ) (w : Seed d) :=
  r2 (P ((maxwellSystem M hM).sample s x k w) - (system P M hM).sample s y k w)

omit [NeZero d] in
theorem sample_past (P : Space d ≃L[ℝ] Space d) (x y : Space d) (s : ℝ) (k : ℕ) :
    Past k (sampleError P M hM s x y k) :=
  ((iterate_past ((maxwellSystem M hM).step s) x k).pair
    (iterate_past ((system P M hM).step s) y k)).comp (fun p => r2 (P p.1-p.2))

theorem sample_step (hp : Orthogonal P) (hd : 2 ≤ d) (hm : ∀ t, 0 ≤ t → Allowed (M t))
    (hb : ∀ i, r2 (P (e i)-e i) ≤ K)
    (hδ : 0 ≤ s) (hδ' : s ≤ 1/2) (x y : Space d) (k : ℕ) :
    (∫ w, sampleError P M hM s x y (k+1) w ∂toss d) ≤
      (∫ w, sampleError P M hM s x y k w ∂toss d) + 2*s*d*K := by
  let H (w : Seed d) := discrepancy P M hM s (k*s)
    ((maxwellSystem M hM).sample s x k w) ((system P M hM).sample s y k w)
  have hH : Past k H :=
    ((iterate_past ((maxwellSystem M hM).step s) x k).pair
      (iterate_past ((system P M hM).step s) y k)).comp
        (fun p => discrepancy P M hM s (k*s) p.1 p.2)
  have he (w : Seed d) : sampleError P M hM s x y (k+1) w = H w (w k) := rfl
  simp_rw [he]
  rw [hH.average]
  have hi := (sample_past hM P x y s k).int
  refine (integral_mono (hH.comp uniform).int (hi.add (integrable_const (2*s*d*K)))
    (fun w => error_step hM hp hd (hm _ (by positivity : 0 ≤ (k:ℝ)*s)) hb hδ hδ' _ _)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hi (integrable_const _)]
  simp

theorem sample_bound (hp : Orthogonal P) (hd : 2 ≤ d) (hm : ∀ t, 0 ≤ t → Allowed (M t))
    (hb : ∀ i, r2 (P (e i)-e i) ≤ K)
    (hδ : 0 ≤ s) (hδ' : s ≤ 1/2) (x y : Space d) (k : ℕ) :
    (∫ w, sampleError P M hM s x y k w ∂toss d) ≤ r2 (P x-y) + 2*(k*s)*d*K := by
  induction k with
  | zero => simp [sampleError,System.sample,iterateSeed]
  | succ k ih =>
    refine (sample_step hM hp hd hm hb hδ hδ' x y k).trans ?_
    rw [Nat.cast_succ]
    linarith only [ih]

#print axioms sample_bound

end Align

end
end Landau.Sharp
