module

public import Landau.ConstantFields

@[expose] public section

/-! Affine interpolation of trajectories from d+1 deterministic starts.
Only finitely many coordinates are used to realize a random initial point.
This avoids any assumption of joint measurability in an uncountable
product of recorded starts. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable {F G : Space d → Space d}

theorem Aff.identity : Aff (fun x : Space d => x) := by
  intro x y c
  simp

theorem Aff.add (hf : Aff F) (hg : Aff G) : Aff (fun x => F x + G x) := by
  intro x y c
  rw [add_sub_add_comm,hf x y c,hg x y c,add_sub_add_comm,smul_add]

theorem Aff.smul (hf : Aff F) (a : ℝ) : Aff (fun x => a • F x) := by
  intro x y c
  rw [← smul_sub,hf x y c,← smul_sub,smul_comm]

theorem Aff.sum {ι : Type} {f : ι → Space d → Space d} (s : Finset ι)
    (h : ∀ i ∈ s, Aff (f i)) : Aff (fun x => ∑ i ∈ s, f i x) := by
  intro x y c
  simp only [← Finset.sum_sub_distrib,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi x y c

theorem Aff.translate (hf : Aff F) (x y : Space d) : F (x+y) - F x = F y - F 0 := by
  simpa using hf x y 1

theorem Aff.comp (hf : Aff F) (hg : Aff G) : Aff (fun x => F (G x)) := by
  intro x y c
  dsimp only
  rw [show G (x+c • y) = G x+c • (G y-G 0) by rw [← hg x y c,add_sub_cancel],
    hf (G x) _ c,← hf.translate (G 0),add_sub_cancel]

def interpolate (F : Space d → Space d) (z : Space d) :=
  F 0 + ∑ i, z i • (F (e i) - F 0)

theorem interpolate_zero (F : Space d → Space d) : interpolate F 0 = F 0 := by
  simp [interpolate]

theorem interpolate_unit (F : Space d → Space d) (i : Fin d) :
    interpolate F (e i) = F (e i) := by
  rw [interpolate,Finset.sum_eq_single i]
  · simp [show e i i = 1 by simp [e]]
  · intro j _ hj
    rw [show e i j = 0 by simp [e,Ne.symm hj],zero_smul]
  · simp

theorem interpolate_aff (F : Space d → Space d) : Aff (interpolate F) := by
  intro x y c
  simp only [interpolate,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
    add_smul,mul_smul,Finset.sum_add_distrib,zero_smul,Finset.sum_const_zero,add_zero,
    Finset.smul_sum,add_sub_add_left_eq_sub,add_sub_cancel_left]

theorem Aff.interpolate_eq (hf : Aff F) (z : Space d) : interpolate F z = F z := by
  have ha (s : Finset (Fin d)) :
      F (∑ i ∈ s, z i • e i) = F 0 + ∑ i ∈ s, z i • (F (e i)-F 0) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm (z i • e i)]
      rw [← sub_add_cancel (F (_ + _)) (F (∑ j ∈ s, z j • e j)),hf _ _ _,ih]
      abel
  have he : ∑ i, z i • e i = z := by
    ext j
    simp [Finset.sum_apply,e]
  exact (ha Finset.univ).symm.trans (congrArg F he)

theorem norm_sum_le (z : Space d) (Y : Fin d → Space d) :
    r2 (∑ i, z i • Y i) ≤ r2 z * ∑ i, r2 (Y i) := by
  calc
    _ ≤ ∑ j, r2 z * ∑ i, (Y i j)^2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z (fun i => Y i j)
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_comm]; rfl

def frameCost (F : Space d → Space d) :=
  2 * (r2 (F 0) + ∑ i, 2 * (r2 (F (e i)) + r2 (F 0)))

theorem Aff.frame_bound (hf : Aff F) (z : Space d) : r2 (F z) ≤ frameCost F * weight z := by
  let Y := fun i => F (e i) - F 0
  have hi := (norm_sum_le z Y).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun i _ => r2_diff (F (e i)) (F 0))) (r2_nonneg z))
  rw [← hf.interpolate_eq z,interpolate]
  refine (r2_triangle (F 0) (∑ i, z i • Y i)).trans ?_
  unfold frameCost weight
  have hh : 0 ≤ ∑ i, 2 * (r2 (F (e i)) + r2 (F 0)) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (add_nonneg (r2_nonneg _) (r2_nonneg _))
  linarith only [hi,hh,mul_nonneg (r2_nonneg (F 0)) (r2_nonneg z)]

variable {S : System d}

theorem System.Affine.step (h : S.Affine) (δ : ℝ) (k : ℕ) (a : Event d) :
    Aff (S.step δ k a) := by
  have hb := Aff.identity.add (h.drift.smul δ)
  have hn := (h.noise a.1 (k*δ)).smul (Real.sqrt δ)
  unfold System.step System.jump move
  cases a.2 with
  | true => exact hb.add hn
  | false => exact hb.sub hn

theorem System.Affine.sample (h : S.Affine) (δ : ℝ) (k : ℕ) (w : Seed d) :
    Aff (fun z => S.sample δ z k w) := by
  induction k with
  | zero => exact Aff.identity
  | succ k ih => exact (h.step δ k (w k)).comp ih

end
end Landau.Velocity.Walk
