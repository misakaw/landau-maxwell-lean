module
public import Sharp.ShiftMotion28
public import Mathlib.Algebra.Order.Chebyshev
public import Landau.SampleSeed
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
  exact div_nonneg (count_nonneg d) (order_pos hd).le

theorem noise_bool_flip (h : ℝ) (a : Channel d) (x : Space d) :
    noise h (a,false) x = -noise h (a,true) x := by
  rcases a with i | ⟨i,j⟩
  · simp [noise_eq_zero_cart]
  · simp [noise,drift,turn,spinCoeff]

theorem noise_coordinate_sq_le [NeZero d] (h : ℝ) (hd : 2 ≤ d)
    (hh : 0 ≤ h) (a : Event d) (x : Space d) (i : Fin d) :
    (noise h a x i)^2 ≤ 4*(h*(count d/order d)*r2 x) := by
  have hc := coord_sq (noise h a x) i
  exact hc.trans (noise_r2_le h hd hh a x)

theorem uniform_center_square_le [NeZero d] (h : ℝ) (hd : 2 ≤ d)
    (hh : 0 ≤ h) (x : Space d) (i : Fin d) (c y : ℝ) :
    uniform (fun a : Event d => (c*y + noise h a x i)^2) ≤
      (c*y)^2 + 4*(h*(count d/order d)*r2 x) := by
  rw [uniform_pair]
  have hp (a : Channel d) :
      ((c*y + noise h (a,true) x i)^2 +
       (c*y + noise h (a,false) x i)^2)/2 ≤
        (c*y)^2 + 4*(h*(count d/order d)*r2 x) := by
    rw [show noise h (a,false) x i = -noise h (a,true) x i by
      exact congrFun (noise_bool_flip h a x) i]
    have he := noise_coordinate_sq_le h hd hh (a,true) x i
    nlinarith only [he, sq_nonneg (c*y)]
  exact (uniform_mono hp).trans_eq (uniform_const (Channel d) _)

theorem noise_coordinate_even_pow_le [NeZero d] (h : ℝ) (hd : 2 ≤ d)
    (hh : 0 ≤ h) (a : Event d) (x : Space d) (i : Fin d) (p : ℕ) :
    (noise h a x i)^(2*p) ≤ (4*(h*(count d/order d)*r2 x))^p := by
  let H := 4*(h*(count d/order d)*r2 x)
  have hη : (noise h a x i)^2 ≤ H := noise_coordinate_sq_le h hd hh a x i
  have hη0 : 0 ≤ (noise h a x i)^2 := sq_nonneg _
  have hH : 0 ≤ H := by
    dsimp [H]
    exact mul_nonneg (by norm_num) (mul_nonneg
      (mul_nonneg hh (countOrder_nonneg hd)) (r2_nonneg x))
  calc
    (noise h a x i)^(2*p) = ((noise h a x i)^2)^p := by rw [pow_mul]
    _ ≤ H^p := pow_le_pow_left₀ hη0 hη p

theorem uniform_center_fourth_le [NeZero d] (h : ℝ) (hd : 2 ≤ d)
    (hh : 0 ≤ h) (x : Space d) (i : Fin d) (c y : ℝ) :
    uniform (fun a : Event d => (c*y + noise h a x i)^4) ≤
      (c*y)^4 + 6*(c*y)^2*(4*(h*(count d/order d)*r2 x)) +
        (4*(h*(count d/order d)*r2 x))^2 := by
  let H := 4*(h*(count d/order d)*r2 x)
  have hH : 0 ≤ H := by
    dsimp [H]
    exact mul_nonneg (by norm_num) (mul_nonneg
      (mul_nonneg hh (countOrder_nonneg hd)) (r2_nonneg x))
  rw [uniform_pair]
  have hp (a : Channel d) :
      ((c*y+noise h (a,true) x i)^4+(c*y+noise h (a,false) x i)^4)/2 ≤
        (c*y)^4+6*(c*y)^2*H+H^2 := by
    rw [show noise h (a,false) x i = -noise h (a,true) x i by
      exact congrFun (noise_bool_flip h a x) i]
    let A := c*y
    let η := noise h (a,true) x i
    have h2 : η^2 ≤ H := by
      dsimp [η,H]
      exact noise_coordinate_sq_le h hd hh (a,true) x i
    have h4 : η^4 ≤ H^2 := by
      calc η^4 = (η^2)^2 := by ring
        _ ≤ H^2 := pow_le_pow_left₀ (sq_nonneg η) h2 2
    have heq : ((A+η)^4+(A-η)^4)/2 = A^4+6*A^2*η^2+η^4 := by ring
    have hmul : 6*A^2*η^2 ≤ 6*A^2*H :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    change ((A+η)^4+(A-η)^4)/2 ≤ A^4+6*A^2*H+H^2
    rw [heq]
    dsimp [A]
    nlinarith only [hmul,h4]
  exact (uniform_mono hp).trans_eq (uniform_const (Channel d) _)

theorem uniform_center_sixth_le [NeZero d] (h : ℝ) (hd : 2 ≤ d)
    (hh : 0 ≤ h) (x : Space d) (i : Fin d) (c y : ℝ) :
    uniform (fun a : Event d => (c*y + noise h a x i)^6) ≤
      (c*y)^6 + 15*(c*y)^4*(4*(h*(count d/order d)*r2 x)) +
        15*(c*y)^2*(4*(h*(count d/order d)*r2 x))^2 +
        (4*(h*(count d/order d)*r2 x))^3 := by
  let H := 4*(h*(count d/order d)*r2 x)
  have hH : 0 ≤ H := by
    dsimp [H]
    exact mul_nonneg (by norm_num) (mul_nonneg
      (mul_nonneg hh (countOrder_nonneg hd)) (r2_nonneg x))
  rw [uniform_pair]
  have hp (a : Channel d) :
      ((c*y+noise h (a,true) x i)^6+(c*y+noise h (a,false) x i)^6)/2 ≤
        (c*y)^6+15*(c*y)^4*H+15*(c*y)^2*H^2+H^3 := by
    rw [show noise h (a,false) x i = -noise h (a,true) x i by
      exact congrFun (noise_bool_flip h a x) i]
    let A := c*y
    let η := noise h (a,true) x i
    have h2 : η^2 ≤ H := by
      dsimp [η,H]
      exact noise_coordinate_sq_le h hd hh (a,true) x i
    have h4 : η^4 ≤ H^2 := by
      calc η^4 = (η^2)^2 := by ring
        _ ≤ H^2 := pow_le_pow_left₀ (sq_nonneg η) h2 2
    have h6 : η^6 ≤ H^3 := by
      calc η^6 = (η^2)^3 := by ring
        _ ≤ H^3 := pow_le_pow_left₀ (sq_nonneg η) h2 3
    have heq : ((A+η)^6+(A-η)^6)/2 =
        A^6+15*A^4*η^2+15*A^2*η^4+η^6 := by ring
    have hmul2 : 15*A^4*η^2 ≤ 15*A^4*H :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have hmul4 : 15*A^2*η^4 ≤ 15*A^2*H^2 :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    change ((A+η)^6+(A-η)^6)/2 ≤
      A^6+15*A^4*H+15*A^2*H^2+H^3
    rw [heq]
    dsimp [A]
    nlinarith only [hmul2,hmul4,h6]
  exact (uniform_mono hp).trans_eq (uniform_const (Channel d) _)

theorem paths_uniform_swap [NeZero d] (n : ℕ)
    (F : Event d → History d → ℝ) :
    uniform (fun a => paths d n (F a)) =
      paths d n (fun w => uniform (fun a => F a w)) := by
  unfold uniform
  rw [← (paths d n).sum Finset.univ F, ← (paths d n).mul]

def coordError (h : ℝ) (i : Fin d) (j : Fin d) (n : ℕ) (w : History d) : ℝ :=
  run h w (e i) j - (1-2*h)^n*(e i j)

theorem coordError_step (h : ℝ) (i : Fin d) (j : Fin d) (n : ℕ) (a : Event d)
    (w : History d) :
    coordError h i j (n+1) (a::w) =
      (1-2*h)*coordError h i j n w + noise h a (run h w (e i)) j := by
  let c := 1-2*h
  have hs : turn h a (run h w (e i)) j =
      c*(run h w (e i) j) + noise h a (run h w (e i)) j := by
    have hv : noise h a (run h w (e i)) j =
        turn h a (run h w (e i)) j - (1-2*h)*(run h w (e i) j) := by
      simp [noise,drift,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    dsimp [c]
    linarith
  change run h (a::w) (e i) j - c^(n+1)*(e i j) = _
  simp only [run]
  rw [pow_succ]
  rw [hs]
  dsimp [coordError,c]
  ring

theorem coordError_second_recurrence [NeZero d] (h : ℝ) (hd : 2 ≤ d)
    (hh : 0 ≤ h) (xBound : ℝ) (_hxBound : 0 ≤ xBound) (i : Fin d) (j : Fin d)
    (n : ℕ) (hstate : ∀ w : History d, w.length = n →
      r2 (run h w (e i)) ≤ xBound) :
    paths d (n+1) (fun w => (coordError h i j (n+1) w)^2) ≤
      (1-2*h)^2 * paths d n (fun w => (coordError h i j n w)^2) +
        4*(h*(count d/order d)*xBound) := by
  rw [paths_succ,paths_uniform_swap]
  have hsmall (w : History d) (hw : w.length = n) :
      uniform (fun a : Event d =>
        (coordError h i j (n+1) (a::w))^2) ≤
        (1-2*h)^2*(coordError h i j n w)^2 + 4*(h*(count d/order d)*xBound) := by
    have hfun : (fun a : Event d => (coordError h i j (n+1) (a::w))^2) =
        (fun a => ((1-2*h)*coordError h i j n w + noise h a (run h w (e i)) j)^2) := by
      funext a
      rw [coordError_step]
    rw [hfun]
    have hu := uniform_center_square_le h hd hh (run h w (e i)) j
      (1-2*h) (coordError h i j n w)
    have hmul : 4*(h*(count d/order d)*r2 (run h w (e i))) ≤
        4*(h*(count d/order d)*xBound) := by
      have hc : 0 ≤ h*(count d/order d) := mul_nonneg hh (countOrder_nonneg hd)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hstate w hw) hc)
        (by norm_num)
    exact hu.trans (by nlinarith only [hmul])
  calc
    paths d n (fun w => uniform (fun a : Event d =>
        (coordError h i j (n+1) (a::w))^2)) ≤
      paths d n (fun w => (1-2*h)^2*(coordError h i j n w)^2 +
        4*(h*(count d/order d)*xBound)) := by
          apply paths_mono
          intro w hw
          exact hsmall w hw
    _ = (1-2*h)^2 * paths d n (fun w => (coordError h i j n w)^2) +
        4*(h*(count d/order d)*xBound) := by
          rw [(paths d n).add,(paths d n).mul,(paths d n).const]

theorem coordError_second_bound [NeZero d] (h : ℝ) (hd : 2 ≤ d)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1/2) (R : ℝ) (hR : 0 ≤ R)
    (i j : Fin d) (N : ℕ) (hstate : ∀ w : History d, w.length ≤ N →
      r2 (run h w (e i)) ≤ R) (n : ℕ) (hn : n ≤ N) :
    paths d n (fun w => (coordError h i j n w)^2) ≤
      n * (4*(h*(count d/order d)*R)) := by
  let H := 4*(h*(count d/order d)*R)
  have hH : 0 ≤ H := by
    dsimp [H]
    exact mul_nonneg (by norm_num) (mul_nonneg
      (mul_nonneg hh0 (countOrder_nonneg hd)) hR)
  have hc : 0 ≤ (1-2*h)^2 ∧ (1-2*h)^2 ≤ 1 := by
    constructor
    · positivity
    · have hcl : 0 ≤ 1-2*h := by linarith
      have hcu : 1-2*h ≤ 1 := by linarith
      nlinarith
  induction n with
  | zero => simp [paths,coordError,run,Chord.Avg.pure,e]
  | succ n ih =>
      have hn' : n ≤ N := Nat.le_of_succ_le hn
      have hr := coordError_second_recurrence h hd hh0 R hR i j n
        (fun w hw => hstate w (by rw [hw]; exact hn'))
      calc
        paths d (n+1) (fun w => (coordError h i j (n+1) w)^2) ≤
            (1-2*h)^2 * paths d n (fun w => (coordError h i j n w)^2) +
              4*(h*(count d/order d)*R) := hr
        _ ≤ ((n+1:ℕ):ℝ) * (4*(h*(count d/order d)*R)) := by
          have hm := mul_le_mul_of_nonneg_left (ih hn') hc.1
          have hcn : (1-2*h)^2 * (n * H) ≤ n * H := by
            calc
              (1-2*h)^2 * (n * H) ≤ 1 * (n * H) :=
                mul_le_mul_of_nonneg_right hc.2 (by positivity)
              _ = n * H := by ring
          have hcalc :
              (1-2*h)^2 * paths d n (fun w => (coordError h i j n w)^2) + H ≤
                (↑n + 1)*(4*(h*(count d/order d)*R)) := by
            calc
              (1-2*h)^2 * paths d n (fun w => (coordError h i j n w)^2) + H ≤
                  (1-2*h)^2 * (n * H) + H := add_le_add_left hm H
              _ ≤ n * H + H := by simpa [add_comm] using add_le_add_left hcn H
              _ = (↑n + 1)*(4*(h*(count d/order d)*R)) := by
                dsimp [H]
                ring
          dsimp [H] at hcalc
          have hcast : (↑n:ℝ)+1 = (↑(n+1):ℝ) := by
            norm_num [Nat.cast_add]
          calc
            (1-2*h)^2 * paths d n (fun w => (coordError h i j n w)^2) +
                4*(h*(count d/order d)*R) ≤
                (↑n + 1)*(4*(h*(count d/order d)*R)) := hcalc
            _ = (↑(n+1):ℝ)*(4*(h*(count d/order d)*R)) := by rw [hcast]

theorem coordError_fourth_recurrence [NeZero d] (h : ℝ) (hd : 2 ≤ d)
    (hh : 0 ≤ h) (R : ℝ) (hR : 0 ≤ R) (i : Fin d) (j : Fin d)
    (n : ℕ) (hstate : ∀ w : History d, w.length = n →
      r2 (run h w (e i)) ≤ R) :
    paths d (n+1) (fun w => (coordError h i j (n+1) w)^4) ≤
      (1-2*h)^4 * paths d n (fun w => (coordError h i j n w)^4) +
        6*(1-2*h)^2*(4*(h*(count d/order d)*R)) *
          paths d n (fun w => (coordError h i j n w)^2) +
        (4*(h*(count d/order d)*R))^2 := by
  let H := 4*(h*(count d/order d)*R)
  have hH : 0 ≤ H := by
    dsimp [H]
    exact mul_nonneg (by norm_num) (mul_nonneg
      (mul_nonneg hh (countOrder_nonneg hd)) hR)
  rw [paths_succ,paths_uniform_swap]
  have hsmall (w : History d) (hw : w.length = n) :
      uniform (fun a : Event d => (coordError h i j (n+1) (a::w))^4) ≤
        (1-2*h)^4*(coordError h i j n w)^4 +
          6*(1-2*h)^2*H*(coordError h i j n w)^2 + H^2 := by
    have hfun : (fun a : Event d => (coordError h i j (n+1) (a::w))^4) =
        (fun a => ((1-2*h)*coordError h i j n w + noise h a (run h w (e i)) j)^4) := by
      funext a
      rw [coordError_step]
    rw [hfun]
    have hu := uniform_center_fourth_le h hd hh (run h w (e i)) j
      (1-2*h) (coordError h i j n w)
    let L := 4*(h*(count d/order d)*r2 (run h w (e i)))
    have hL : 0 ≤ L := by
      dsimp [L]
      exact mul_nonneg (by norm_num) (mul_nonneg
        (mul_nonneg hh (countOrder_nonneg hd)) (r2_nonneg _))
    have hle : L ≤ H := by
      dsimp [L,H]
      have hc : 0 ≤ h*(count d/order d) := mul_nonneg hh (countOrder_nonneg hd)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hstate w hw) hc)
        (by norm_num)
    have hsq : L^2 ≤ H^2 := pow_le_pow_left₀ hL hle 2
    have hmul : 6*((1-2*h)*coordError h i j n w)^2*L ≤
        6*((1-2*h)*coordError h i j n w)^2*H :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    calc
      uniform (fun a : Event d =>
          ((1-2*h)*coordError h i j n w + noise h a (run h w (e i)) j)^4) ≤
          ((1-2*h)*coordError h i j n w)^4 +
            6*((1-2*h)*coordError h i j n w)^2*L + L^2 := by
              simpa [L] using hu
      _ ≤ (1-2*h)^4*(coordError h i j n w)^4 +
            6*(1-2*h)^2*H*(coordError h i j n w)^2 + H^2 := by
              nlinarith only [hmul,hsq]
  calc
    paths d n (fun w => uniform (fun a : Event d =>
        (coordError h i j (n+1) (a::w))^4)) ≤
      paths d n (fun w => (1-2*h)^4*(coordError h i j n w)^4 +
        6*(1-2*h)^2*H*(coordError h i j n w)^2 + H^2) := by
          apply paths_mono
          intro w hw
          exact hsmall w hw
    _ = (1-2*h)^4 * paths d n (fun w => (coordError h i j n w)^4) +
          6*(1-2*h)^2*H*paths d n (fun w => (coordError h i j n w)^2) + H^2 := by
          rw [(paths d n).add,(paths d n).add,(paths d n).mul,(paths d n).mul,
            (paths d n).const]

theorem coordError_fourth_bound [NeZero d] (h : ℝ) (hd : 2 ≤ d)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1/2) (R : ℝ) (hR : 0 ≤ R)
    (i j : Fin d) (N : ℕ) (hstate : ∀ w : History d, w.length ≤ N →
      r2 (run h w (e i)) ≤ R) (n : ℕ) (hn : n ≤ N) :
    paths d n (fun w => (coordError h i j n w)^4) ≤
      3*(n:ℝ)^2*(4*(h*(count d/order d)*R))^2 := by
  let H := 4*(h*(count d/order d)*R)
  have hH : 0 ≤ H := by
    dsimp [H]
    exact mul_nonneg (by norm_num) (mul_nonneg
      (mul_nonneg hh0 (countOrder_nonneg hd)) hR)
  have hc2 : 0 ≤ (1-2*h)^2 ∧ (1-2*h)^2 ≤ 1 := by
    constructor
    · positivity
    · have hc0 : 0 ≤ 1-2*h := by linarith
      have hc1 : 1-2*h ≤ 1 := by linarith
      nlinarith
  have hc4 : 0 ≤ (1-2*h)^4 ∧ (1-2*h)^4 ≤ 1 := by
    constructor
    · positivity
    · have := hc2.2
      have hn : 0 ≤ (1-2*h)^2 := sq_nonneg _
      nlinarith
  induction n with
  | zero => simp [paths,coordError,run,Chord.Avg.pure,e]
  | succ n ih =>
      have hn' : n ≤ N := Nat.le_of_succ_le hn
      have h2 := coordError_second_bound h hd hh0 hh1 R hR i j N hstate n hn'
      have hr := coordError_fourth_recurrence h hd hh0 R hR i j n
        (fun w hw => hstate w (by rw [hw]; exact hn'))
      have hnon4 : 0 ≤ paths d n (fun w => (coordError h i j n w)^4) := by
        have hp := paths_mono (k := n) (f := fun _ : History d => 0)
          (g := fun w => (coordError h i j n w)^4) (by intro w hw; positivity)
        rw [(paths d n).const] at hp
        exact hp
      have hterm4 : (1-2*h)^4 * paths d n
          (fun w => (coordError h i j n w)^4) ≤ 3*(n:ℝ)^2*H^2 := by
        calc
          _ ≤ 1 * paths d n (fun w => (coordError h i j n w)^4) :=
            mul_le_mul_of_nonneg_right hc4.2 hnon4
          _ ≤ 1*(3*(n:ℝ)^2*H^2) := mul_le_mul_of_nonneg_left (ih hn') (by norm_num)
          _ = 3*(n:ℝ)^2*H^2 := by ring
      have hterm2 : 6*(1-2*h)^2*H * paths d n
          (fun w => (coordError h i j n w)^2) ≤ 6*(n:ℝ)*H^2 := by
        calc
          _ ≤ 6*(1-2*h)^2*H*((n:ℝ)*H) := by
            apply mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ 6*(n:ℝ)*H^2 := by
            calc
              6*(1-2*h)^2*H*((n:ℝ)*H) = 6*(n:ℝ)*((1-2*h)^2*H^2) := by ring
              _ ≤ 6*(n:ℝ)*(1*H^2) := by
                apply mul_le_mul_of_nonneg_left
                · exact mul_le_mul_of_nonneg_right hc2.2 (sq_nonneg H)
                · positivity
              _ = 6*(n:ℝ)*H^2 := by ring
      have hnum : 3*(n:ℝ)^2+6*(n:ℝ)+1 ≤ 3*((n:ℝ)+1)^2 := by
        have hn : 0 ≤ (n:ℝ) := by positivity
        nlinarith
      have hnum' := mul_le_mul_of_nonneg_right hnum (sq_nonneg H)
      calc
        paths d (n+1) (fun w => (coordError h i j (n+1) w)^4) ≤
            (1-2*h)^4*paths d n (fun w => (coordError h i j n w)^4) +
              6*(1-2*h)^2*H*paths d n (fun w => (coordError h i j n w)^2) + H^2 := hr
        _ ≤ 3*(n:ℝ)^2*H^2 + 6*(n:ℝ)*H^2 + H^2 := by
          exact add_le_add (add_le_add hterm4 hterm2) le_rfl
        _ ≤ 3*((n:ℝ)+1)^2*H^2 := by nlinarith only [hnum']
        _ = 3*((n+1:ℕ):ℝ)^2*H^2 := by norm_num [Nat.cast_add]

theorem coordError_sixth_recurrence [NeZero d] (h : ℝ) (hd : 2 ≤ d)
    (hh : 0 ≤ h) (R : ℝ) (hR : 0 ≤ R) (i : Fin d) (j : Fin d)
    (n : ℕ) (hstate : ∀ w : History d, w.length = n →
      r2 (run h w (e i)) ≤ R) :
    paths d (n+1) (fun w => (coordError h i j (n+1) w)^6) ≤
      (1-2*h)^6 * paths d n (fun w => (coordError h i j n w)^6) +
        15*(1-2*h)^4*(4*(h*(count d/order d)*R)) *
          paths d n (fun w => (coordError h i j n w)^4) +
        15*(1-2*h)^2*(4*(h*(count d/order d)*R))^2 *
          paths d n (fun w => (coordError h i j n w)^2) +
        (4*(h*(count d/order d)*R))^3 := by
  let H := 4*(h*(count d/order d)*R)
  have hH : 0 ≤ H := by
    dsimp [H]
    exact mul_nonneg (by norm_num) (mul_nonneg
      (mul_nonneg hh (countOrder_nonneg hd)) hR)
  rw [paths_succ,paths_uniform_swap]
  have hsmall (w : History d) (hw : w.length = n) :
      uniform (fun a : Event d => (coordError h i j (n+1) (a::w))^6) ≤
        (1-2*h)^6*(coordError h i j n w)^6 +
          15*(1-2*h)^4*H*(coordError h i j n w)^4 +
          15*(1-2*h)^2*H^2*(coordError h i j n w)^2 + H^3 := by
    have hfun : (fun a : Event d => (coordError h i j (n+1) (a::w))^6) =
        (fun a => ((1-2*h)*coordError h i j n w + noise h a (run h w (e i)) j)^6) := by
      funext a
      rw [coordError_step]
    rw [hfun]
    have hu := uniform_center_sixth_le h hd hh (run h w (e i)) j
      (1-2*h) (coordError h i j n w)
    let L := 4*(h*(count d/order d)*r2 (run h w (e i)))
    have hL : 0 ≤ L := by
      dsimp [L]
      exact mul_nonneg (by norm_num) (mul_nonneg
        (mul_nonneg hh (countOrder_nonneg hd)) (r2_nonneg _))
    have hle : L ≤ H := by
      dsimp [L,H]
      have hc : 0 ≤ h*(count d/order d) := mul_nonneg hh (countOrder_nonneg hd)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hstate w hw) hc)
        (by norm_num)
    have hsq : L^2 ≤ H^2 := pow_le_pow_left₀ hL hle 2
    have hcb : L^3 ≤ H^3 := pow_le_pow_left₀ hL hle 3
    have hmul4 : 15*((1-2*h)*coordError h i j n w)^4*L ≤
        15*((1-2*h)*coordError h i j n w)^4*H :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have hmul2 : 15*((1-2*h)*coordError h i j n w)^2*L^2 ≤
        15*((1-2*h)*coordError h i j n w)^2*H^2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    calc
      uniform (fun a : Event d =>
          ((1-2*h)*coordError h i j n w + noise h a (run h w (e i)) j)^6) ≤
          ((1-2*h)*coordError h i j n w)^6 +
            15*((1-2*h)*coordError h i j n w)^4*L +
            15*((1-2*h)*coordError h i j n w)^2*L^2 + L^3 := by
              simpa [L] using hu
      _ ≤ (1-2*h)^6*(coordError h i j n w)^6 +
            15*(1-2*h)^4*H*(coordError h i j n w)^4 +
            15*(1-2*h)^2*H^2*(coordError h i j n w)^2 + H^3 := by
              nlinarith only [hmul4,hmul2,hcb]
  calc
    paths d n (fun w => uniform (fun a : Event d =>
        (coordError h i j (n+1) (a::w))^6)) ≤
      paths d n (fun w => (1-2*h)^6*(coordError h i j n w)^6 +
        15*(1-2*h)^4*H*(coordError h i j n w)^4 +
        15*(1-2*h)^2*H^2*(coordError h i j n w)^2 + H^3) := by
          apply paths_mono
          intro w hw
          exact hsmall w hw
    _ = (1-2*h)^6 * paths d n (fun w => (coordError h i j n w)^6) +
          15*(1-2*h)^4*H*paths d n (fun w => (coordError h i j n w)^4) +
          15*(1-2*h)^2*H^2*paths d n (fun w => (coordError h i j n w)^2) + H^3 := by
          rw [(paths d n).add,(paths d n).add,(paths d n).add,
            (paths d n).mul,(paths d n).mul,(paths d n).mul,(paths d n).const]

theorem coordError_sixth_bound [NeZero d] (h : ℝ) (hd : 2 ≤ d)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1/2) (R : ℝ) (hR : 0 ≤ R)
    (i j : Fin d) (N : ℕ) (hstate : ∀ w : History d, w.length ≤ N →
      r2 (run h w (e i)) ≤ R) (n : ℕ) (hn : n ≤ N) :
    paths d n (fun w => (coordError h i j n w)^6) ≤
      15*(n:ℝ)^3*(4*(h*(count d/order d)*R))^3 := by
  let H := 4*(h*(count d/order d)*R)
  have hH : 0 ≤ H := by
    dsimp [H]
    exact mul_nonneg (by norm_num) (mul_nonneg
      (mul_nonneg hh0 (countOrder_nonneg hd)) hR)
  have hc2 : 0 ≤ (1-2*h)^2 ∧ (1-2*h)^2 ≤ 1 := by
    constructor
    · positivity
    · have hc0 : 0 ≤ 1-2*h := by linarith
      have hc1 : 1-2*h ≤ 1 := by linarith
      nlinarith
  have hc4 : 0 ≤ (1-2*h)^4 ∧ (1-2*h)^4 ≤ 1 := by
    constructor
    · positivity
    · have := hc2.2
      have hn : 0 ≤ (1-2*h)^2 := sq_nonneg _
      nlinarith
  have hc6 : 0 ≤ (1-2*h)^6 ∧ (1-2*h)^6 ≤ 1 := by
    constructor
    · positivity
    · have := hc2.2
      have hn : 0 ≤ (1-2*h)^2 := sq_nonneg _
      nlinarith
  induction n with
  | zero => simp [paths,coordError,run,Chord.Avg.pure,e]
  | succ n ih =>
      have hn' : n ≤ N := Nat.le_of_succ_le hn
      have h2 := coordError_second_bound h hd hh0 hh1 R hR i j N hstate n hn'
      have h4 := coordError_fourth_bound h hd hh0 hh1 R hR i j N hstate n hn'
      have hr := coordError_sixth_recurrence h hd hh0 R hR i j n
        (fun w hw => hstate w (by rw [hw]; exact hn'))
      have hterm6 : (1-2*h)^6 * paths d n
          (fun w => (coordError h i j n w)^6) ≤ 15*(n:ℝ)^3*H^3 := by
        have hp := paths_mono (k := n) (f := fun _ : History d => 0)
          (g := fun w => (coordError h i j n w)^6) (by intro w hw; positivity)
        rw [(paths d n).const] at hp
        calc
          _ ≤ 1 * paths d n (fun w => (coordError h i j n w)^6) :=
            mul_le_mul_of_nonneg_right hc6.2 hp
          _ ≤ 1*(15*(n:ℝ)^3*H^3) := mul_le_mul_of_nonneg_left (ih hn') (by norm_num)
          _ = 15*(n:ℝ)^3*H^3 := by ring
      have hterm4 : 15*(1-2*h)^4*H * paths d n
          (fun w => (coordError h i j n w)^4) ≤ 45*(n:ℝ)^2*H^3 := by
        calc
          _ ≤ 15*(1-2*h)^4*H*(3*(n:ℝ)^2*H^2) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
          _ ≤ 15*1*H*(3*(n:ℝ)^2*H^2) := by
            have hcoef : (1-2*h)^4*H ≤ 1*H := mul_le_mul_of_nonneg_right hc4.2 hH
            have hnon : 0 ≤ 15*(3*(n:ℝ)^2*H^2) := by positivity
            nlinarith only [hcoef,hnon]
          _ = 45*(n:ℝ)^2*H^3 := by ring
      have hterm2 : 15*(1-2*h)^2*H^2 * paths d n
          (fun w => (coordError h i j n w)^2) ≤ 15*(n:ℝ)*H^3 := by
        calc
          _ ≤ 15*(1-2*h)^2*H^2*((n:ℝ)*H) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ 15*(n:ℝ)*H^3 := by
            have hcoef : (1-2*h)^2 ≤ 1 := hc2.2
            calc
              15*(1-2*h)^2*H^2*((n:ℝ)*H) =
                  15*(n:ℝ)*((1-2*h)^2*H^3) := by ring
              _ ≤ 15*(n:ℝ)*(1*H^3) := by
                apply mul_le_mul_of_nonneg_left
                · exact mul_le_mul_of_nonneg_right hcoef (by positivity)
                · positivity
              _ = 15*(n:ℝ)*H^3 := by ring
      have hnum : 15*(n:ℝ)^3+45*(n:ℝ)^2+15*(n:ℝ)+1 ≤
          15*((n:ℝ)+1)^3 := by
        have hn : 0 ≤ (n:ℝ) := by positivity
        nlinarith
      have hnum' := mul_le_mul_of_nonneg_right hnum (pow_nonneg hH 3)
      calc
        paths d (n+1) (fun w => (coordError h i j (n+1) w)^6) ≤
            (1-2*h)^6*paths d n (fun w => (coordError h i j n w)^6) +
              15*(1-2*h)^4*H*paths d n (fun w => (coordError h i j n w)^4) +
              15*(1-2*h)^2*H^2*paths d n (fun w => (coordError h i j n w)^2) + H^3 := hr
        _ ≤ 15*(n:ℝ)^3*H^3 +45*(n:ℝ)^2*H^3+15*(n:ℝ)*H^3+H^3 := by
          exact add_le_add (add_le_add (add_le_add hterm6 hterm4) hterm2) le_rfl
        _ ≤ 15*((n:ℝ)+1)^3*H^3 := by nlinarith only [hnum']
        _ = 15*((n+1:ℕ):ℝ)^3*H^3 := by norm_num [Nat.cast_add]

theorem run_unit_state_bound [NeZero d] (hd : 2 ≤ d) (t : ℝ) (N m : ℕ)
    (hN : 0 < N) (hm : m ≤ N) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (i : Fin d) (w : History d) (hw : w.length = m) :
    r2 (run (t/(N:ℝ)) w (e i)) ≤ Real.exp (gainRate d) := by
  let h := t/(N:ℝ)
  have hnon : 0 ≤ h := div_nonneg ht0 (Nat.cast_nonneg _)
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast hN
  have hle : h ≤ 1 := by
    dsimp [h]
    apply (div_le_one hNpos).2
    have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hN)
    linarith
  have hg : 1 ≤ gain d h := gain_ge hd hnon
  have hbase : gain d h ≤ Real.exp (gainRate d*h) := by
    simpa [gain,add_comm] using Real.add_one_le_exp (gainRate d*h)
  have hp := pow_le_pow_left₀ (le_trans (by norm_num) hg) hbase N
  have hpow : gain d h ^ N ≤ Real.exp (gainRate d*t) := by
    rw [← Real.exp_natCast_mul] at hp
    have heq : (N:ℝ)*(gainRate d*h) = gainRate d*t := by
      dsimp [h]
      field_simp
    simpa [heq] using hp
  have hmle : gain d h ^ m ≤ gain d h ^ N :=
    pow_le_pow_right₀ hg (Nat.cast_le.mpr hm)
  have hr := run_r2_le hd h hnon hle w (e i)
  rw [hw,basis_r2] at hr
  rw [mul_one] at hr
  have hrate : 0 ≤ gainRate d := gainRate_nonneg hd
  have htime : gainRate d*t ≤ gainRate d := by
    calc
      gainRate d*t ≤ gainRate d*1 := mul_le_mul_of_nonneg_left ht1 hrate
      _ = gainRate d := by ring
  exact hr.trans (hmle.trans (hpow.trans (Real.exp_le_exp.mpr htime)))

theorem coordError_sixth_time_bound [NeZero d] (hd : 2 ≤ d)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (N k : ℕ)
    (hN : 2 ≤ N) (hk : k ≤ N) (i j : Fin d) :
    paths d k (fun w => (coordError (t/(N:ℝ)) i j k w)^6) ≤
      15*(4*(count d/order d)*Real.exp (gainRate d))^3*t^3 := by
  have hNposNat : 0 < N := by omega
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast hNposNat
  have hNreal : 2 ≤ (N:ℝ) := by exact_mod_cast hN
  have hstep0 : 0 ≤ t/(N:ℝ) := div_nonneg ht0 (Nat.cast_nonneg _)
  have hstepHalf : t/(N:ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ hNpos).2
    nlinarith
  have hstate : ∀ w : History d, w.length ≤ N →
      r2 (run (t/(N:ℝ)) w (e i)) ≤ Real.exp (gainRate d) := by
    intro w hw
    exact run_unit_state_bound hd t N w.length hNposNat hw ht0 ht1 i w rfl
  have hm := coordError_sixth_bound (t/(N:ℝ)) hd hstep0 hstepHalf
    (Real.exp (gainRate d)) (Real.exp_nonneg _) i j N hstate k hk
  let A := 4*(count d/order d)*Real.exp (gainRate d)
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (mul_nonneg (by norm_num) (countOrder_nonneg hd))
      (Real.exp_nonneg (gainRate d))
  have hratio : (k:ℝ)*t/(N:ℝ) ≤ t := by
    apply (div_le_iff₀ hNpos).2
    calc
      (k:ℝ)*t ≤ (N:ℝ)*t := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) ht0
      _ = t*(N:ℝ) := by ring
  calc
    paths d k (fun w => (coordError (t/(N:ℝ)) i j k w)^6) ≤
        15*(k:ℝ)^3*(4*((t/(N:ℝ))*(count d/order d)*Real.exp (gainRate d)))^3 := by
          simpa using hm
    _ = 15*A^3*((k:ℝ)*t/(N:ℝ))^3 := by dsimp [A]; ring
    _ ≤ 15*A^3*t^3 := by
          have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (k:ℝ)*t/(N:ℝ)) hratio 3
          exact mul_le_mul_of_nonneg_left hpow (by positivity)

theorem r2_cube_le_sum_sixth (x : Space d) :
    r2 x ^ 3 ≤ (d:ℝ)^2 * ∑ j, (x j)^6 := by
  have hp := pow_sum_le_card_mul_sum_pow
    (s := Finset.univ) (f := fun j : Fin d => (x j)^2)
    (fun j hj => sq_nonneg (x j)) 2
  rw [r2]
  calc
    (∑ j, (x j)^2)^3 ≤ (d:ℝ)^2 * ∑ j, ((x j)^2)^3 := by simpa using hp
    _ = (d:ℝ)^2 * ∑ j, (x j)^6 := by
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      ring

theorem coordError_vector_sixth_time_bound [NeZero d] (hd : 2 ≤ d)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (N k : ℕ)
    (hN : 2 ≤ N) (hk : k ≤ N) (i : Fin d) :
    paths d k (fun w => r2 (run (t/(N:ℝ)) w (e i) -
      (1-2*(t/(N:ℝ)))^k • e i)^3) ≤
      15*(d:ℝ)^3*(4*(count d/order d)*Real.exp (gainRate d))^3*t^3 := by
  have hcoords := fun j => coordError_sixth_time_bound hd t ht0 ht1 N k hN hk i j
  calc
    paths d k (fun w => r2 (run (t/(N:ℝ)) w (e i) -
        (1-2*(t/(N:ℝ)))^k • e i)^3) ≤
      paths d k (fun w => (d:ℝ)^2 * ∑ j,
        (coordError (t/(N:ℝ)) i j k w)^6) := by
          apply paths_mono
          intro w hw
          simpa [coordError,r2,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] using
            r2_cube_le_sum_sixth (run (t/(N:ℝ)) w (e i) -
              (1-2*(t/(N:ℝ)))^k • e i)
    _ = (d:ℝ)^2 * ∑ j, paths d k
          (fun w => (coordError (t/(N:ℝ)) i j k w)^6) := by
          rw [(paths d k).mul,(paths d k).sum Finset.univ]
    _ ≤ (d:ℝ)^2 * ∑ j,
          (15*(4*(count d/order d)*Real.exp (gainRate d))^3*t^3) := by
          apply mul_le_mul_of_nonneg_left
          · exact Finset.sum_le_sum fun j hj => hcoords j
          · positivity
    _ = 15*(d:ℝ)^3*(4*(count d/order d)*Real.exp (gainRate d))^3*t^3 := by
          simp [Finset.sum_const,nsmul_eq_mul]
          ring

def finiteHistory (k : ℕ) (w : Seed d) : History d :=
  match k with
  | 0 => []
  | k+1 => w k :: finiteHistory k w

@[simp] theorem finiteHistory_zero (w : Seed d) : finiteHistory 0 w = [] := rfl
@[simp] theorem finiteHistory_succ (k : ℕ) (w : Seed d) :
    finiteHistory (k+1) w = w k :: finiteHistory k w := rfl

theorem finiteHistory_length (k : ℕ) (w : Seed d) : (finiteHistory k w).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [finiteHistory_succ,ih]

theorem finiteHistory_past (k : ℕ) : Past k (finiteHistory (d:=d) k) := by
  intro w v he
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [finiteHistory_succ]
      congr 1
      · exact he k (by omega)
      · exact ih (fun n hn => he n (by omega))

theorem integral_uniform_past [NeZero d] {k : ℕ} (F : Seed d → Event d → ℝ)
    (hF : ∀ a, Past k (fun w => F w a)) :
    (∫ w, uniform (F w) ∂toss d) = uniform (fun a => ∫ w, F w a ∂toss d) := by
  unfold uniform
  rw [integral_const_mul]
  rw [integral_finsetSum Finset.univ (fun a ha => (hF a).int)]

theorem paths_integral [NeZero d] (k : ℕ) (f : History d → ℝ) :
    (∫ w, f (finiteHistory k w) ∂toss d) = paths d k f := by
  induction k generalizing f with
  | zero => simp [finiteHistory,paths,Chord.Avg.pure]
  | succ k ih =>
      let F : Seed d → Event d → ℝ := fun w a => f (a :: finiteHistory k w)
      have hF : Past k F := by
        intro w v hw
        funext a
        dsimp [F]
        rw [finiteHistory_past k w v hw]
      have hFa (a : Event d) : Past k (fun w => F w a) :=
        hF.comp (fun g : Event d → ℝ => g a)
      calc
        (∫ w, f (finiteHistory (k+1) w) ∂toss d) =
            ∫ w, F w (w k) ∂toss d := by rfl
        _ = ∫ w, uniform (F w) ∂toss d := hF.average
        _ = uniform (fun a => ∫ w, F w a ∂toss d) := integral_uniform_past F hFa
        _ = uniform (fun a => paths d k (fun w => f (a::w))) := by
          congr 1
          funext a
          simpa [F] using ih (fun w => f (a::w))
        _ = paths d (k+1) f := (paths_succ k f).symm

theorem paths_run_coordinate_mean [NeZero d] (h : ℝ) (n : ℕ) (i j : Fin d) :
    paths d n (fun w => run h w (e i) j) = (1-2*h)^n*(e i j) := by
  induction n with
  | zero => simp [paths,run,Chord.Avg.pure,e]
  | succ n ih =>
    rw [paths_succ]
    calc
      uniform (fun a => paths d n (fun w => run h (a::w) (e i) j)) =
          uniform (fun a => paths d n (fun w => turn h a (run h w (e i)) j)) := by
        congr 1
      _ = paths d n (fun w => uniform (fun a => turn h a (run h w (e i)) j)) :=
        paths_uniform_swap n (fun a w => turn h a (run h w (e i)) j)
      _ = paths d n (fun w => (1-2*h)*(run h w (e i) j)) := by
        congr 1
        funext w
        exact uniform_turn_coordinate h (run h w (e i)) j
      _ = (1-2*h)*paths d n (fun w => run h w (e i) j) := (paths d n).mul _ _
      _ = (1-2*h)^(n+1)*(e i j) := by rw [ih,pow_succ]; ring

end Chord.Shift

end
end Landau.Sharp
