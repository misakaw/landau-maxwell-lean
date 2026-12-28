module
public import Sharp.ChordMean
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ}

namespace Chord.Shift

private theorem countOrder_nonneg (hd : 2 ≤ d) : 0 ≤ count d/order d := by
  have hc : 0 ≤ count d := count_nonneg d
  have ho : 0 < order d := order_pos hd
  exact div_nonneg hc ho.le

def drift (h : ℝ) (x : Space d) : Space d := (1-2*h) • x

def noise (h : ℝ) (a : Event d) (x : Space d) : Space d :=
  turn h a x - drift h x

theorem noise_eq_zero_cart (h : ℝ) (i : Fin d) (b : Bool) (x : Space d) :
    noise h (.inl i,b) x = 0 := by
  simp [noise,drift,turn]

theorem noise_r2_le [NeZero d] (h : ℝ) (hd : 2 ≤ d) (hh : 0 ≤ h)
    (a : Event d) (x : Space d) :
    r2 (noise h a x) ≤ 4*(h*(count d/order d)*r2 x) := by
  rcases a with ⟨ch,b⟩
  rcases ch with i | ⟨i,j⟩
  · rw [noise_eq_zero_cart]
    have hz : r2 (0:Space d) = 0 := by simp [r2]
    rw [hz]
    have hfac : 0 ≤ h*(count d/order d) := by
      exact mul_nonneg hh (countOrder_nonneg hd)
    exact mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) (mul_nonneg hfac (r2_nonneg x))
  · have hspin : r2 (spinVec i j x) ≤ 4*r2 x := spinVec_bound x i j
    have hfac : 0 ≤ h*(count d/order d) := by
      exact mul_nonneg hh (countOrder_nonneg hd)
    have hcoef : spinCoeff d h b ^ 2 = h*(count d/order d) :=
      spinCoeff_square hd hh b
    have hnoise : noise h (.inr (i,j),b) x = spinCoeff d h b • spinVec i j x := by
      simp [noise,drift,turn,add_sub_cancel_left]
    rw [hnoise]
    rw [r2_smul,hcoef]
    calc
      h*(count d/order d)*r2 (spinVec i j x) ≤
          h*(count d/order d)*(4*r2 x) :=
        mul_le_mul_of_nonneg_left hspin hfac
      _ = 4*(h*(count d/order d)*r2 x) := by ring

theorem noise_sixth_le [NeZero d] (h : ℝ) (hd : 2 ≤ d) (hh : 0 ≤ h)
    (a : Event d) (x : Space d) :
    (r2 (noise h a x))^3 ≤ (4*(h*(count d/order d)*r2 x))^3 := by
  have hn := noise_r2_le h hd hh a x
  have hp : 0 ≤ r2 (noise h a x) := r2_nonneg _
  have hfac : 0 ≤ h*(count d/order d) := by
    exact mul_nonneg hh (countOrder_nonneg hd)
  have hq : 0 ≤ 4*(h*(count d/order d)*r2 x) :=
    mul_nonneg (by norm_num) (mul_nonneg hfac (r2_nonneg x))
  exact pow_le_pow_left₀ hp hn 3

theorem uniform_noise_sixth_le [NeZero d] (h : ℝ) (hd : 2 ≤ d) (hh : 0 ≤ h)
    (x : Space d) :
    uniform (fun a : Event d => (r2 (noise h a x))^3) ≤
      (4*(h*(count d/order d)*r2 x))^3 := by
  calc
    uniform (fun a : Event d => (r2 (noise h a x))^3) ≤
        uniform (fun _ : Event d => (4*(h*(count d/order d)*r2 x))^3) :=
      uniform_mono fun a => noise_sixth_le h hd hh a x
    _ = (4*(h*(count d/order d)*r2 x))^3 := uniform_const (Event d) _

theorem uniform_turn_coordinate [NeZero d] (h : ℝ) (x : Space d) (i : Fin d) :
    uniform (fun a : Event d => turn h a x i) = (1-2*h)*x i := by
  rw [uniform_pair]
  have hp (a : Channel d) :
      (turn h (a,true) x i + turn h (a,false) x i)/2 = (1-2*h)*x i := by
    rcases a with j | ⟨j,k⟩
    · simp [turn]
    · simp only [turn,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      simp [spinCoeff]
      ring
  simp_rw [hp]
  rw [uniform_const]

theorem uniform_noise_coordinate_odd [NeZero d] (h : ℝ) (x : Space d)
    (i : Fin d) (p : ℕ) :
    uniform (fun a : Event d => (noise h a x i)^(2*p+1)) = 0 := by
  rw [uniform_pair]
  have hp (a : Channel d) :
      ((noise h (a,true) x i)^(2*p+1) +
        (noise h (a,false) x i)^(2*p+1))/2 = 0 := by
    rcases a with j | ⟨j,k⟩
    · simp [noise_eq_zero_cart]
    · have ht : noise h (.inr (j,k),true) x i =
          -noise h (.inr (j,k),false) x i := by
        simp [noise,drift,turn,spinCoeff]
      rw [ht]
      have hodd : Odd (2*p+1) := ⟨p, by omega⟩
      rw [hodd.neg_pow]
      ring
  simp_rw [hp]
  exact uniform_const (Channel d) 0

def run (h : ℝ) : History d → Space d → Space d
  | [], x => x
  | a::w, x => turn h a (run h w x)

theorem run_add (h : ℝ) (w : History d) (x y : Space d) :
    run h w (x+y) = run h w x + run h w y := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [run,ih,turn_add]

theorem run_smul (h : ℝ) (w : History d) (x : Space d) (c : ℝ) :
    run h w (c • x) = c • run h w x := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [run,ih,turn_smul]

theorem turn_sub (h : ℝ) (a : Event d) (x y : Space d) :
    turn h a (x-y) = turn h a x - turn h a y := by
  have hy : -y = (-1:ℝ) • y := by ext i; simp
  rw [sub_eq_add_neg,turn_add,hy,turn_smul]
  ext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem run_sub (h : ℝ) (w : History d) (x y : Space d) :
    run h w (x-y) = run h w x - run h w y := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [run,ih,turn_sub]

theorem run_r2_le [NeZero d] (hd : 2 ≤ d) (h : ℝ) (hh : 0 ≤ h)
    (hle : h ≤ 1) (w : History d) (x : Space d) :
    r2 (run h w x) ≤ (gain d h)^(w.length)*r2 x := by
  induction w with
  | nil => simp [run]
  | cons a w ih =>
    simp only [List.length_cons,run]
    have hg : 0 ≤ gain d h := (le_trans (by norm_num) (gain_ge hd hh))
    calc
      r2 (turn h a (run h w x)) ≤ gain d h*r2 (run h w x) :=
        turn_upper hd hh hle a (run h w x)
      _ ≤ gain d h*((gain d h)^w.length*r2 x) :=
        mul_le_mul_of_nonneg_left ih hg
      _ = (gain d h)^(w.length+1)*r2 x := by rw [pow_succ]; ring

theorem run_difference_r2_le [NeZero d] (hd : 2 ≤ d) (h : ℝ)
    (hh : 0 ≤ h) (hle : h ≤ 1) (w : History d) (i : Fin d) :
    r2 (run h w (e i)-run h w 0) ≤ (gain d h)^(w.length) := by
  have hz : run h w (0:Space d) = 0 := by
    have hs := run_smul h w (e i) (0:ℝ)
    simpa using hs
  rw [hz,sub_zero]
  simpa [basis_r2] using run_r2_le hd h hh hle w (e i)

end Chord.Shift

end
end Landau.Sharp
