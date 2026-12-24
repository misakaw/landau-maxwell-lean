module

public import Landau.SampleDifference
public import Landau.WalkContinuous

@[expose] public section

/-! All deterministic initial states and all linearly growing systems share
a single sequence of signs and channels. A coordinate driver is itself a
constant-noise system, so no separate tightness result is needed. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


structure Model (d : ℕ) where
  sys : System d
  control : sys.Controlled
  start : Space d

abbrev Tag (d : ℕ) := Model d × ℝ × Fin d
abbrev Records (d : ℕ) := Tag d → ℝ

def tick (n : ℕ) (t : ℝ) := grid (mesh 1 n) t

theorem tick_mono (n : ℕ) (h : s ≤ t) : tick n s ≤ tick n t :=
  grid_mono (mesh_pos zero_lt_one _) h

@[simp] theorem tick_zero (n : ℕ) : tick n 0 = 0 := by simp [tick,grid]

theorem tick_lower (n : ℕ) (ht : 0 ≤ t) : tick n t * mesh 1 n ≤ t :=
  grid_lower (mesh_pos zero_lt_one _) ht

def Model.value (M : Model d) (t : ℝ) (r : Records d) : Space d := fun i => r (M,t,i)

def Model.approx (M : Model d) (n : ℕ) (t : ℝ) : Seed d → Space d :=
  M.sys.sample (mesh 1 n) M.start (tick n t)

def record (n : ℕ) (w : Seed d) : Records d := fun p =>
  p.1.approx n p.2.1 w p.2.2

theorem Model.read (M : Model d) (n : ℕ) (t : ℝ) (w : Seed d) :
    M.value t (record n w) = M.approx n t w := rfl

theorem Model.past (M : Model d) (n : ℕ) (t : ℝ) : Past (tick n t) (M.approx n t) :=
  iterate_past _ _ _

theorem Model.sample_bound [NeZero d] (M : Model d) (t : ℝ) (i : Fin d) :
    ∃ C : ℝ, ∀ᶠ n in refineNat, Integrable (fun w => M.approx n t w i ^ 2) (toss d) ∧
      (∫ w, M.approx n t w i ^ 2 ∂toss d) ≤ C := by
  obtain ⟨C,hC⟩ := M.control (max t 0) (le_max_right _ _)
  refine ⟨Real.exp ((1+3*C)*max t 0) * weight M.start,Eventually.of_forall fun n => ?_⟩
  have hp := mesh_pos (show (0:ℝ)<1 by norm_num) n
  have hh := (M.past n t).comp (fun x => x i ^ 2)
  have ht : tick n t * mesh 1 n ≤ max t 0 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (tick_mono n (le_max_left _ _))) hp.le).trans
      (tick_lower n (le_max_right t 0))
  refine ⟨hh.int,le_trans ?_ (hC.sample_weight M.start hp.le (mesh_one n) ht)⟩
  exact integral_mono hh.int ((M.past n t).comp weight).int fun w =>
    (coord_sq (M.approx n t w) i).trans (le_add_of_nonneg_left zero_le_one)

variable [NeZero d]

def basisSystem (a : Channel d) : System d where
  drift _ := 0
  noise b _ _ := if a = b then e 0 else 0
  drift_smooth := contDiff_const
  noise_smooth _ _ := contDiff_const
  joint _ := continuous_const

def meter (a : Channel d) : Model d where
  sys := basisSystem a
  control := by
    intro T _
    refine ⟨1,zero_le_one,fun x => ?_,fun b _ _ x => ?_⟩
    · simpa [basisSystem,r2] using (weight_pos x).le
    · change r2 (if a=b then e 0 else (0:Space d)) ≤ 1 * weight x
      split
      · rw [basis_r2,one_mul]
        exact weight_ge x
      · simpa [r2] using (weight_pos x).le
  start := 0

def driver (a : Channel d) (t : ℝ) (r : Records d) := (meter a).value t r 0

theorem meter_sample (a : Channel d) (δ : ℝ) (k : ℕ) (w : Seed d) :
    (basisSystem a).sample δ 0 k w 0 = signal δ a k w := by
  induction k with
  | zero => rw [signal_zero]; rfl
  | succ k ih =>
    rw [sample_move,signal_succ]
    change move δ _ 0 (if a=(w k).1 then e 0 else 0) (w k).2 0 = _
    by_cases ha : a = (w k).1 <;> cases hw : (w k).2 <;>
      simp [move,ha,kick,hw,e,ih,sub_eq_add_neg] <;> simpa [ha] using ih

theorem driver_read (a : Channel d) (t : ℝ) (n : ℕ) (w : Seed d) :
    driver a t (record n w) = signal (mesh 1 n) a (tick n t) w :=
  meter_sample _ _ _ _

end
end Landau.Velocity.Walk
