module
public import Sharp.TangentTicks28
public import Sharp.TangentScale28
public import Sharp.TangentForcing28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Tangent

open ProbabilityTheory Landau.Velocity.Atom
open scoped NNReal

variable {q : ℕ} {j : Fin (q+1)} {v x : Space (q+1)} {c θ : ℝ}


variable (E : Experiment (q+1))

def proc (j : Fin (q+1)) (c : ℝ) (v : Space (q+1)) := E.path (model j c v)

def localStep (j : Fin (q+1)) (c : ℝ) (v : Space (q+1)) :=
  itoStep (fun _ => (-2 * v j) • e j) (coeff j c v) E.brown (proc E j c v)

def left (j : Fin (q+1)) (c : ℝ) (v : Space (q+1)) :=
  itoSum (fun _ => (-2 * v j) • e j) (coeff j c v) E.brown (proc E j c v) (fun _ => 0)

@[fun_prop] theorem proc_meas (j : Fin (q+1)) (c : ℝ) (v : Space (q+1)) (t : ℝ) :
    Measurable (proc E j c v t) := E.path_meas _ _

theorem localStep_eq (j : Fin (q+1)) (c : ℝ) (v : Space (q+1)) (s t : ℝ)
    (w : Records (q+1)) :
    localStep E j c v s t w = (t-s) • (-2 * v j) • e j +
      loadStep j c v s (proc E j c v s w) (brownStep E.brown s t w) := rfl

theorem left_eq (j : Fin (q+1)) (c : ℝ) (v : Space (q+1)) (π : ℕ → ℝ) (N : ℕ)
    (w : Records (q+1)) :
    left E j c v π N w = ∑ k ∈ Finset.range N, localStep E j c v (π k) (π (k+1)) w := by
  simp only [left,itoSum,zero_add,localStep]

theorem cold_step (hq : 0 < q) (j : Fin (q+1)) (c : ℝ) (v : Space (q+1)) (s t : ℝ)
    (w : Records (q+1)) (i : Fin q) :
    localStep E j c v s t w (j.succAbove i) =
      horizontal q (v j) * (D E j (v j) t w i - D E j (v j) s w i) := by
  rw [localStep_eq,Pi.add_apply,loadStep_cold,D_sub,← mix_cold hq]
  simp [e,(Fin.succAbove_ne j i).symm]

theorem hot_step (j : Fin (q+1)) (c : ℝ) (v : Space (q+1)) (s t : ℝ)
    (w : Records (q+1)) :
    localStep E j c v s t w j =
      -2 * v j * (t-s) + (Real.sqrt (2*axial q c s) * brownStep E.brown s t w (.inl j) -
      Real.sqrt (2/q) * ∑ i : Fin q, dot (angular j (j.succAbove i)) (brownStep E.brown s t w) *
        (side j (proc E j c v s w) i + side j v i)) := by
  rw [localStep_eq,Pi.add_apply,loadStep_hot]
  simp [e,mul_comm]

theorem cold_sum (hq : 0 < q) (j : Fin (q+1)) (c : ℝ) (v : Space (q+1))
    (π : ℕ → ℝ) (N : ℕ) (w : Records (q+1)) (i : Fin q) :
    left E j c v π N w (j.succAbove i) =
      horizontal q (v j) * (D E j (v j) (π N) w i - D E j (v j) (π 0) w i) := by
  simp only [left_eq,Finset.sum_apply,cold_step E hq,← Finset.mul_sum]
  rw [Finset.sum_range_sub (fun k => D E j (v j) (π k) w i)]

theorem left_limit (he : E.ContinuousPaths) (j : Fin (q+1)) (c : ℝ) (v : Space (q+1))
    (ht : 0 ≤ t) {π : ℕ → ℕ → ℝ} (hπ : ∀ r : ℝ, 0 < r →
      ∀ᶠ n in atTop, Partition (π n) (n+1) t r) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      Integrable (fun w => r2 (proc E j c v t w - left E j c v (π n) (n+1) w)) E.P ∧
        (∫ w, r2 (proc E j c v t w - left E j c v (π n) (n+1) w) ∂E.P) < ε := by
  intro ε hε
  obtain ⟨r,hr,h⟩ := (solves E he j c v).limit t ht ε hε
  exact (hπ r hr).mono fun n hn => h _ _ hn

end Tangent

end
end Landau.Sharp
