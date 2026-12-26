module
public import Sharp.CovLow
public import Sharp.CovAxes
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


theorem cv_cost {d : ℕ} {ν : Curve d} {t : ℝ} (hv : MomentFlow ν) (ht : 0 < t)
    (n : ℕ) (hr : Regular (flowLog ν (regR n) (regS n) t)) (hs : 13/16 ≤ scale t) :
    sliceCost ν n t ≤ 1 + 1/(d:ℝ) := by
  have hd := hv.dim
  have hq := order_pos hd
  let m := 1/order d
  have he : m = 1/order d := rfl
  have ha : 0 ≤ m := by unfold m;positivity
  have hu : m ≤ 1 := by
    have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
    exact (div_le_one hq).mpr (by unfold order;linarith)
  have hn : (d:ℝ)/order d=1+m := by rw [he];field_simp;unfold order;ring
  have he' : 1/(d:ℝ) = m/(1+m) := by
    rw [← hn,he]
    field_simp
  rw [he']
  rcases le_total (1/6) m with hm|hm
  · exact cv_low hv ht n hr he ⟨hm,hu⟩ hs
  have hmr : m ∈ Icc (0:ℝ) (1/6) := ⟨ha,hm⟩
  have hh := heat_late hd ht hs
  rw [← he,hn] at hh
  have hy := heatRatio_pos hd t
  have ⟨hs₀,hs₁⟩ := scale_range ht
  have hcase (δ z : ℝ) (hw : δ = 0 ∧ z = 25/36 ∨ δ = 1/6 ∧ z = 0)
      (hδ : ∀ i, sourceTemperature ν n i ≤ (d:ℝ)-δ*order d)
      (hz : z*order d^2 ≤ ∑ i, (sourceTemperature ν n i - 1)^2) :
      sliceCost ν n t ≤ 1 + m/(1+m) := by
    have hdlt : δ = 0 ∨ δ = 1/6 := hw.imp And.left And.left
    have h₀ : 0 ≤ δ := by rcases hdlt with rfl|rfl <;> norm_num
    have hD := cv_den_pos hs₁.le
    have hN := cv_num_pos hmr h₀ ⟨hs₀.le,hs₁.le⟩
    have hc (i : Fin d) : scale t^2*info (flowLog ν (regR n) (regS n) t) i ≤
        cvDen (scale t)/cvNum m δ (scale t) := by
      have hi := cv_axes hv ht hmr he hdlt n hδ i
      unfold cvClock at hi
      rw [div_mul_eq_mul_div,div_le_iff₀ hD] at hi
      rw [le_div_iff₀ hN]
      linarith only [hi]
    apply (cv_variance hv ht n hr he hz hc).trans
    rw [← mul_div_assoc]
    exact cv_cost_rule hmr ⟨hs,hs₁.le⟩ hy.le hh hw
  by_cases hb : ∀ i, sourceTemperature ν n i ≤ (d:ℝ)-1/6*order d
  · apply hcase (1/6) 0 (Or.inr ⟨rfl,rfl⟩) hb
    rw [zero_mul]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  push Not at hb
  obtain ⟨i,hi⟩ := hb
  refine hcase 0 (25/36) (Or.inl ⟨rfl,rfl⟩) ?_ ?_
  · intro j
    obtain ⟨hT,htr,_,_⟩ := physical_signed_source hd hv ht.le n hr
    have h := Finset.single_le_sum (s := Finset.univ) (f := sourceTemperature ν n)
      (fun k _ => hT k) (Finset.mem_univ j)
    rw [zero_mul,sub_zero]
    exact h.trans_eq htr
  apply le_trans _ (Finset.single_le_sum (s := Finset.univ)
    (f := fun j => (sourceTemperature ν n j - 1)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i))
  have h : 5/6*order d ≤ sourceTemperature ν n i - 1 := by
    unfold order at hi ⊢
    linarith only [hi]
  linarith only [pow_le_pow_left₀ (by positivity) h 2]

end
end Landau.Sharp
