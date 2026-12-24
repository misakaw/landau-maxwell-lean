module

public import Landau.FourierEdges

@[expose] public section

/-! For a real function a negative edge can be conjugated before
integration by parts. Both signs then use the nonnegative low mode
|n|−1, and the same two-copy budget controls their sum. -/

namespace Landau.Fourier
open Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {a m D : ℤ → ℝ} {M G B : ℝ}

theorem low_reflected (ha : ∀ i, 0 ≤ a i) (hA : Summable a) (s : Finset ℤ) (hs : 0 ∉ s) :
    (∑ i ∈ s, a ↑(lowEdge i).natAbs) ≤ 2 * ∑' n, a n := by
  have hu (i : ℤ) (hi : i ∈ s) : a ↑(lowEdge i).natAbs ≤ a (-i-1) + a (i-1) := by
    have hz : i ≠ 0 := fun he => hs (he ▸ hi)
    by_cases hl : i < 0
    · rw [show (↑(lowEdge i).natAbs : ℤ) = -i-1 by unfold lowEdge; split <;> omega]
      exact le_add_of_nonneg_right (ha _)
    rw [show (↑(lowEdge i).natAbs : ℤ) = i-1 by unfold lowEdge; split <;> omega]
    exact le_add_of_nonneg_left (ha _)
  refine (Finset.sum_le_sum hu).trans ?_
  rw [Finset.sum_add_distrib,two_mul]
  exact add_le_add (image_bound ha hA (f := fun i => -i-1) (by intro i j h; dsimp only at h; omega) s)
    (image_bound ha hA (f := fun i => i-1) (by intro i j h; dsimp only at h; omega) s)

variable {low : ℤ → ℤ}

theorem finite_edges (hL : ∀ s : Finset ℤ, 0 ∉ s →
    (∑ i ∈ s, a (low i)) ≤ 2 * ∑' n, a n) (ha : ∀ i, 0 ≤ a i) (hm : ∀ i, 0 ≤ m i)
    (hG : Summable (fun n : ℤ => (n:ℝ)^2*((n:ℝ)^2-1)*m n))
    (eM : M / 4 = ∑' n, a n) (eG : G = 4 * ∑' n : ℤ, (n:ℝ)^2*((n:ℝ)^2-1)*m n)
    (hp : ∀ n, n ≠ 0 → |D n| ≤ Real.sqrt (a (low n)*m (highEdge n)))
    (s : Finset ℤ) (hs : 0 ∉ s) : 4 * (∑ n ∈ s, |D n|) ≤ Real.sqrt (M*G/6) := by
  let u n := Real.sqrt (a (low n))
  let v n := Real.sqrt (m (highEdge n))
  have hx : (∑ n ∈ s, |D n|) ≤ ∑ n ∈ s, u n * v n := by
    refine Finset.sum_le_sum fun n hn => ?_
    exact (hp n (fun he => hs (he ▸ hn))).trans_eq (Real.sqrt_mul (ha _) _)
  have hy := (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hx 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq s u v)
  simp only [u,v,Real.sq_sqrt (ha _),Real.sq_sqrt (hm _)] at hy
  have hz := hy.trans (mul_le_mul (hL s hs) (high_bound hm hG s hs)
    (Finset.sum_nonneg (fun _ _ => hm _))
    (mul_nonneg (by norm_num) (tsum_nonneg ha)))
  rw [← eM] at hz
  apply Real.le_sqrt_of_sq_le
  rw [eG]
  linarith only [hz]

theorem estimate_general (hL : ∀ s : Finset ℤ, 0 ∉ s →
    (∑ i ∈ s, a (low i)) ≤ 2 * ∑' n, a n) (ha : ∀ i, 0 ≤ a i) (hm : ∀ i, 0 ≤ m i)
    (hG : Summable (fun n : ℤ => (n:ℝ)^2*((n:ℝ)^2-1)*m n))
    (eM : M / 4 = ∑' n, a n) (eG : G = 4 * ∑' n : ℤ, (n:ℝ)^2*((n:ℝ)^2-1)*m n)
    (h0 : 4*|D 0| ≤ B/2)
    (hp : ∀ n, n ≠ 0 → |D n| ≤ Real.sqrt (a (low n)*m (highEdge n))) :
    |4 * ∑' n, D n| ≤ B / 2 + Real.sqrt (M*G/6) := by
  have hb (s : Finset ℤ) : 4*(∑ n ∈ s, |D n|) ≤ B/2 + Real.sqrt (M*G/6) := by
    have ht := finite_edges hL ha hm hG eM eG hp (s.erase 0) (Finset.notMem_erase _ _)
    by_cases hz : 0 ∈ s
    · rw [← Finset.add_sum_erase s (fun n => |D n|) hz,mul_add]
      exact add_le_add h0 ht
    · rw [Finset.erase_eq_of_notMem hz] at ht
      linarith only [ht,h0,abs_nonneg (D 0)]
  have hi : Summable (fun n => ‖D n‖) := by
    simp only [Real.norm_eq_abs]
    exact summable_of_sum_le (c := (B/2 + Real.sqrt (M*G/6))/4) (fun _ => abs_nonneg _)
      (fun s => (le_div_iff₀' (by norm_num : (0:ℝ)<4)).mpr (hb s))
  have hh : Tendsto (fun s : Finset ℤ => ∑ n ∈ s, D n) atTop (𝓝 (∑' n, D n)) :=
    hi.of_norm.hasSum
  refine le_of_tendsto (hh.const_mul 4).abs (Eventually.of_forall fun s => ?_)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)).trans (hb s)

theorem reflected_estimate (ha : ∀ i, 0 ≤ a i) (hm : ∀ i, 0 ≤ m i) (hA : Summable a)
    (hG : Summable (fun n : ℤ => (n:ℝ)^2*((n:ℝ)^2-1)*m n))
    (eM : M / 4 = ∑' n, a n) (eG : G = 4 * ∑' n : ℤ, (n:ℝ)^2*((n:ℝ)^2-1)*m n)
    (h0 : 4*|D 0| ≤ B/2)
    (hp : ∀ n, n ≠ 0 → |D n| ≤ Real.sqrt (a ↑(lowEdge n).natAbs*m (highEdge n))) :
    |4 * ∑' n, D n| ≤ B / 2 + Real.sqrt (M*G/6) :=
  estimate_general (low := fun n => ↑(lowEdge n).natAbs) (low_reflected ha hA) ha hm hG eM eG h0 hp

end
end Landau.Fourier
