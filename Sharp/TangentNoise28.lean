module
public import Sharp.TangentRotation28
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

def signal (j : Fin (q+1)) (a : ℝ) (i : Index q) (t : ℝ) (w : Records (q+1)) :=
  dot (rotate j a i) (fun k => E.brown k t w)

def D (j : Fin (q+1)) (a : ℝ) (t : ℝ) (w : Records (q+1)) : Space q :=
  fun i => signal E j a (.inl i) t w

def F (j : Fin (q+1)) (a : ℝ) (t : ℝ) (w : Records (q+1)) (i : Option (Fin q)) :=
  signal E j a (.inr i) t w

theorem signal_projection (j : Fin (q+1)) (a : ℝ) (i : Index q) (t : ℝ≥0) :
    signal E j a i t = projection E.brown (rotate j a i) t := rfl

@[fun_prop] theorem signal_meas (j : Fin (q+1)) (a : ℝ) (i : Index q) (t : ℝ) :
    Measurable (signal E j a i t) :=
  Finset.measurable_fun_sum _ fun k _ => measurable_const.mul (E.brown_meas k t)

@[fun_prop] theorem D_meas (j : Fin (q+1)) (a : ℝ) (t : ℝ) :
    Measurable (D E j a t) := Measurable.of_eval (fun i => signal_meas E j a (.inl i) t)

@[fun_prop] theorem F_meas (j : Fin (q+1)) (a : ℝ) (t : ℝ) :
    Measurable (F E j a t) := Measurable.of_eval (fun i => signal_meas E j a (.inr i) t)

theorem signal_standard (hq : 0 < q) (he : E.ContinuousPaths) (j : Fin (q+1))
    (a : ℝ) (i : Index q) :
    IsBrownianReal (fun t : ℝ≥0 => signal E j a i t) E.P :=
  E.direction_brownian he _ (rotate_unit hq j a i)

theorem signal_zero (j : Fin (q+1)) (a : ℝ) :
    ∀ᵐ w ∂E.P, ∀ i, signal E j a i 0 w = 0 := by
  filter_upwards [E.brown_zero] with w hw i
  simp [signal,dot,hw]

theorem D_zero (j : Fin (q+1)) (a : ℝ) :
    ∀ᵐ w ∂E.P, D E j a 0 w = 0 := by
  filter_upwards [signal_zero E j a] with w hw
  exact funext fun i => hw (.inl i)

theorem signal_sub (j : Fin (q+1)) (a : ℝ) (i : Index q)
    (s t : ℝ) (w : Records (q+1)) :
    signal E j a i t w - signal E j a i s w =
      dot (rotate j a i) (brownStep E.brown s t w) := by
  simp only [signal,dot,brownStep,mul_sub,Finset.sum_sub_distrib]

theorem D_sub (j : Fin (q+1)) (a : ℝ) (s t : ℝ) (w : Records (q+1)) (i : Fin q) :
    D E j a t w i - D E j a s w i =
      cosMix q a * brownStep E.brown s t w (.inl (j.succAbove i)) +
      sinMix q a * dot (angular j (j.succAbove i)) (brownStep E.brown s t w) := by
  rw [D,D,signal_sub,rotate,dot_plane]

theorem F_sub (j : Fin (q+1)) (a : ℝ) (s t : ℝ) (w : Records (q+1)) (i : Fin q) :
    F E j a t w (some i) - F E j a s w (some i) =
      sinMix q a * brownStep E.brown s t w (.inl (j.succAbove i)) -
      cosMix q a * dot (angular j (j.succAbove i)) (brownStep E.brown s t w) := by
  rw [F,F,signal_sub,rotate,dot_plane,neg_mul,sub_eq_add_neg]

theorem F_none (j : Fin (q+1)) (a : ℝ) (s t : ℝ) (w : Records (q+1)) :
    F E j a t w none - F E j a s w none = brownStep E.brown s t w (.inl j) := by
  rw [F,F,signal_sub,rotate,dot_cart]

end Tangent

end
end Landau.Sharp
