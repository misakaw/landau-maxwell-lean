module
public import Sharp.Pearl29Cauchy
public import Sharp.Pearl29Clip
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Pearl
variable {d : ℕ}

open Landau.Velocity.LocalLimit Landau.Velocity.Atom Landau.Angular Landau.Sharp.Dual
open Glide
variable {k : Fin d} {n : ℕ} {g f z p q w : Space d → ℝ}
  {F P : ℕ → Space d → ℝ} {R : ℕ → Packet d} {μ : Measure (Space d)}
  {a b t u c r s L M K B : ℝ}

theorem small_scale (L : ℝ) (ha : 0 < a) : ∃ t : ℝ, 0 < t ∧ t^2*L ≤ a := by
  have h : Tendsto (fun t : ℝ => t^2*L) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (h₀.pow 2).mul_const L
  obtain ⟨t,ht,hh⟩ := (eventually_mem_nhdsWithin.and (h.eventually (gt_mem_nhds ha))).exists
  exact ⟨t,ht,hh.le⟩

theorem budget (L M : ℝ) (ha : 0 < a) :
    ∃ K b : ℝ, 0 < K ∧ 0 < b ∧ ∀ r s, r ≤ b → s ≤ b →
      a/3 + 4*K*r + 2*K^2*s + 4/K^2*(L+M) ≤ a := by
  obtain ⟨x,hx,h₁⟩ := small_scale (4*(L+M)) (show 0 < a/3 by positivity)
  let K := x⁻¹
  let b := a/3/(4*K+2*K^2)
  have hk : 0 < K := inv_pos.mpr hx
  refine ⟨K,b,hk,by unfold b; positivity,fun r s hr hs => ?_⟩
  have he : 4/K^2*(L+M) = x^2*(4*(L+M)) := by unfold K; simp [div_eq_mul_inv]; ring
  have hd : (4*K+2*K^2)*b = a/3 := mul_div_cancel₀ _ (by positivity)
  rw [he]
  linarith only [h₁,hd,mul_le_mul_of_nonneg_left hr hk.le,
    mul_le_mul_of_nonneg_left hs (sq_nonneg K)]

theorem uniform (hg : Density g) (hl : Tendsto (fun i => gap (F i) g) atTop (𝓝 0))
    (hr : ∀ᶠ i in atTop, Regular k (F i) (P i) 1 3 ∧ Continuous (P i))
    (ha : 0 < a) :
    ∃ w : Space d → ℝ, Continuous w ∧ (∃ B, 0 < B ∧ ∀ x, |w x| ≤ B) ∧
      ∀ᶠ i in atTop, Bound (loss (F i) (P i) w) a := by
  obtain ⟨t,ht,ht'⟩ := small_scale 3 (show 0 < a/3 by positivity)
  obtain ⟨K,b,hk,hb,hh⟩ := budget 3 ((1/t)^4) ha
  obtain ⟨i,⟨hi,hc⟩,he⟩ := (hr.and (gaps hg hl (hr.mono fun _ h => h.1) hb)).exists
  have hw := trim_cont ht hc
  have hu := trim_cap ht (P i)
  refine ⟨_,hw,⟨1/t,by positivity,hu⟩,?_⟩
  filter_upwards [hr,he] with j hj hji
  have hf := hj.1
  have hm := (trim_bound ht hi hc).weaken ht'
  have hd : AEStronglyMeasurable (loss (F j) (P j) (trim t (P i))) :=
    hf.int.aestronglyMeasurable.mul ((hj.2.sub hw).pow 2).aestronglyMeasurable
  have hx := loss_bound hk hf.int hi.int hf.nonneg hi.nonneg hf.deriv hi.deriv
    hd hm hf.moment (bounded_four hf hw hu)
  exact hx.weaken (hh _ _ (by rw [gap_comm]; exact hji.2) (by rw [gap_comm]; exact hji.1))

#print axioms uniform

end Pearl
end
end Landau.Sharp
