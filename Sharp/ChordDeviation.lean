module
public import Sharp.ChordAverages
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

variable {α : Type*} {c : ℝ → ℝ} {T : ℝ}

theorem variance_eq (A : Avg α) (f : α → ℝ) (b : ℝ) :
    A (fun x => (f x-b)^2) =
    A (fun x => (f x-A f)^2) + (A f-b)^2 := by
  have he (z : ℝ) : A (fun x => (f x-z)^2) =
      A (fun x => f x^2) - (2*z)*A f + z^2 := by
    rw [← A.mul,← A.sub,← A.const (z^2),← A.add]
    exact congrArg A.val (funext fun x => by ring)
  rw [he b,he (A f)]
  ring

theorem variance_shift (A : Avg α) (f : α → ℝ) (v b : ℝ) :
    A (fun x => (f x+v-b)^2) =
    A (fun x => (f x-A f)^2) + (A f+v-b)^2 := by
  simp_rw [show ∀ x : ℝ, x+v-b = x-(b-v) by intro x; ring]
  exact variance_eq A f _

theorem turnScale_bounds (hh : 0 ≤ h) (hs : h ≤ 1/2) :
    0 ≤ turnScale h ∧ turnScale h ≤ 1 := by
  unfold turnScale
  constructor <;> nlinarith

theorem integrated_bound (hh : 0 ≤ h) (hs : h ≤ 1/2)
    (hc : ∀ t, 0 ≤ t → 0 ≤ c t ∧ c t ≤ 2) (k : ℕ) :
    0 ≤ integrated 2 c h k ∧ integrated 2 c h k ≤ 4*k*h := by
  induction k with
  | zero => simp [integrated]
  | succ k ih =>
    have ht := turnScale_bounds hh hs
    have hu := hc (k*h) (by positivity)
    rw [integrated_succ,Nat.cast_succ]
    change 0 ≤ turnScale h * integrated 2 c h k + h*(2*c (k*h)) ∧ _
    refine ⟨add_nonneg (mul_nonneg ht.1 ih.1) (mul_nonneg hh
      (mul_nonneg (by norm_num) hu.1)),?_⟩
    have hb := mul_le_mul_of_nonneg_right ht.2 ih.1
    unfold turnScale at hb
    linarith only [hb,ih.2,mul_le_mul_of_nonneg_left hu.2 hh]

def smallCoeff (d : ℕ) (T : ℝ) := (4*T)*(4+gainRate d)+4*count d

theorem step_deviation (hd : 2 ≤ d) (hh : 0 ≤ h) (hs : h ≤ 1/2)
    (hc : ∀ t, 0 ≤ t → 0 ≤ c t ∧ c t ≤ 2) {k : ℕ} (hk : k*h ≤ T)
    (a : Event d) (p : Space d) :
    |integrated 2 c h k * r2 (dual h a p) + input (scalar c (k*h)) h a p -
        integrated 2 c h k * r2 p| ≤ smallCoeff d T * h * r2 p := by
  have ht := integrated_bound hh hs hc k
  have hu := hc (k*h) (by positivity)
  have hi := input_bound (m := scalar c (k*h)) (fun _ => hu.1) (fun _ => hu.2) hh a p
  have hx := turn_diff hd hh (show h ≤ 1 by linarith) (a.1,!a.2) p
  rw [add_sub_right_comm,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg ht.1,abs_of_nonneg hi.1]
  have hT : integrated 2 c h k ≤ 4*T := by linarith only [ht.2,hk]
  refine (add_le_add (mul_le_mul hT hx (abs_nonneg _) (ht.1.trans hT)) hi.2).trans_eq ?_
  unfold smallCoeff
  ring

#print axioms step_deviation

end Chord

end
end Landau.Sharp
