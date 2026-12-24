module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# Angular edges indexed by their midpoint

Nonzero midpoints have distinct high endpoints, with angular weight
at least twelve. The low endpoints cost at most two copies of the
Laplacian energy. The finite estimates also prove absolute summability
before passing to the infinite series.
-/

namespace Landau.Fourier
open Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

def lowEdge (n : ℤ) := if n < 0 then n+1 else n-1
def highEdge (n : ℤ) := if n < 0 then n-1 else if n = 0 then 0 else n+1

theorem highEdge_inj : Function.Injective highEdge := by
  intro i j h
  unfold highEdge at h
  split_ifs at h <;> omega

theorem high_order {n : ℤ} (hn : n ≠ 0) :
    12 ≤ (highEdge n : ℝ)^2 * ((highEdge n : ℝ)^2-1) := by
  have he : highEdge n ≤ -2 ∨ 2 ≤ highEdge n := by
    unfold highEdge
    split_ifs <;> omega
  have hs : (4:ℝ) ≤ (highEdge n : ℝ)^2 := by
    rcases he with ha|ha
    · have hz : (highEdge n:ℝ) ≤ -2 := by exact_mod_cast ha
      nlinarith
    · have hz : (2:ℝ) ≤ highEdge n := by exact_mod_cast ha
      nlinarith
  nlinarith

theorem gap_weight_nn (n : ℤ) : 0 ≤ (n:ℝ)^2 * ((n:ℝ)^2-1) := by
  by_cases he : n = 0
  · simp [he]
  have hs : 1 ≤ (n:ℝ)^2 := by
    rcases lt_or_gt_of_ne he with hl|hl
    · have hz : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith
    · have hz : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hs)

variable {a m D : ℤ → ℝ} {M G B : ℝ}

theorem image_bound (ha : ∀ i, 0 ≤ a i) (hA : Summable a)
    {f : ℤ → ℤ} (hf : Function.Injective f) (s : Finset ℤ) :
    ∑ i ∈ s, a (f i) ≤ ∑' n, a n := by
  rw [← Finset.sum_image hf.injOn]
  exact hA.sum_le_tsum _ (fun i _ => ha i)

theorem low_bound (ha : ∀ i, 0 ≤ a i) (hA : Summable a) (s : Finset ℤ) :
    (∑ i ∈ s, a (lowEdge i)) ≤ 2 * ∑' n, a n := by
  have hu (i : ℤ) : a (lowEdge i) ≤ a (i+1) + a (i-1) := by
    unfold lowEdge
    split
    · exact le_add_of_nonneg_right (ha _)
    · exact le_add_of_nonneg_left (ha _)
  refine (Finset.sum_le_sum (fun i _ => hu i)).trans ?_
  rw [Finset.sum_add_distrib,two_mul]
  exact add_le_add (image_bound ha hA (f := fun i => i+1) (by intro i j h; dsimp only at h; omega) s)
    (image_bound ha hA (f := fun i => i-1) (by intro i j h; dsimp only at h; omega) s)

theorem high_bound (hm : ∀ i, 0 ≤ m i)
    (hG : Summable (fun n : ℤ => (n:ℝ)^2*((n:ℝ)^2-1)*m n))
    (s : Finset ℤ) (hs : 0 ∉ s) :
    (∑ i ∈ s, m (highEdge i)) ≤ (∑' n : ℤ, (n:ℝ)^2*((n:ℝ)^2-1)*m n) / 12 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<12),mul_comm,Finset.mul_sum]
  refine le_trans ?_ (image_bound (fun n => mul_nonneg (gap_weight_nn n) (hm n)) hG highEdge_inj s)
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (high_order (fun he => hs (he ▸ hi))) (hm _)

theorem finite_other (ha : ∀ i, 0 ≤ a i) (hm : ∀ i, 0 ≤ m i) (hA : Summable a)
    (hG : Summable (fun n : ℤ => (n:ℝ)^2*((n:ℝ)^2-1)*m n))
    (eM : M / 4 = ∑' n, a n) (eG : G = 4 * ∑' n : ℤ, (n:ℝ)^2*((n:ℝ)^2-1)*m n)
    (hp : ∀ n, n ≠ 0 → |D n| ≤ Real.sqrt (a (lowEdge n)*m (highEdge n)))
    (s : Finset ℤ) (hs : 0 ∉ s) : 4 * (∑ n ∈ s, |D n|) ≤ Real.sqrt (M*G/6) := by
  let u n := Real.sqrt (a (lowEdge n))
  let v n := Real.sqrt (m (highEdge n))
  have hx : (∑ n ∈ s, |D n|) ≤ ∑ n ∈ s, u n * v n := by
    refine Finset.sum_le_sum fun n hn => ?_
    exact (hp n (fun he => hs (he ▸ hn))).trans_eq (Real.sqrt_mul (ha _) _)
  have hy := (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hx 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq s u v)
  simp only [u,v,Real.sq_sqrt (ha _),Real.sq_sqrt (hm _)] at hy
  have hz := hy.trans (mul_le_mul (low_bound ha hA s) (high_bound hm hG s hs)
    (Finset.sum_nonneg (fun _ _ => hm _))
    (mul_nonneg (by norm_num) (tsum_nonneg ha)))
  rw [← eM] at hz
  apply Real.le_sqrt_of_sq_le
  rw [eG]
  linarith only [hz]

theorem edge_estimate (ha : ∀ i, 0 ≤ a i) (hm : ∀ i, 0 ≤ m i) (hA : Summable a)
    (hG : Summable (fun n : ℤ => (n:ℝ)^2*((n:ℝ)^2-1)*m n))
    (eM : M / 4 = ∑' n, a n) (eG : G = 4 * ∑' n : ℤ, (n:ℝ)^2*((n:ℝ)^2-1)*m n)
    (h0 : 4*|D 0| ≤ B/2)
    (hp : ∀ n, n ≠ 0 → |D n| ≤ Real.sqrt (a (lowEdge n)*m (highEdge n))) :
    |4 * ∑' n, D n| ≤ B / 2 + Real.sqrt (M*G/6) := by
  have hb (s : Finset ℤ) : 4*(∑ n ∈ s, |D n|) ≤ B/2 + Real.sqrt (M*G/6) := by
    have ht := finite_other ha hm hA hG eM eG hp (s.erase 0) (Finset.notMem_erase _ _)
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

end
end Landau.Fourier
