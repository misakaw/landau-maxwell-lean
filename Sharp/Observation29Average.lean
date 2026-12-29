module
public import Sharp.Recursion29Word
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Observation

open scoped BigOperators
variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
    {F G : ∀ n, Ω n → ℝ} {b : ℝ}

theorem average_zero
    (hf : ∀ w : ∀ n, Ω n, Tendsto (fun n => F n (w n)) atTop (𝓝 0)) :
    Tendsto (fun n => 𝔼 u, F n u) atTop (𝓝 0) := by
  have hmax (n : ℕ) : ∃ v, ∀ u, |F n u| ≤ |F n v| := by
    obtain ⟨v,_,hv⟩ := Finset.exists_max_image Finset.univ
      (fun u => |F n u|) Finset.univ_nonempty
    exact ⟨v,fun u => hv u (Finset.mem_univ _)⟩
  choose w hw using hmax
  have hb (n : ℕ) : |𝔼 u, F n u| ≤ |F n (w n)| := by
    apply abs_le.mpr
    constructor
    · exact (Fintype.expect_const (ι:=Ω n) (-|F n (w n)|)).symm.le.trans
        (Finset.expect_le_expect fun i _ => (abs_le.mp (hw n i)).1)
    exact (Finset.expect_le_expect (fun i _ => (abs_le.mp (hw n i)).2)).trans_eq
      (Fintype.expect_const (ι:=Ω n) _)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Metric.tendsto_nhds.mp (hf w) ε he] with n hn
  simp only [Real.dist_eq,sub_zero] at hn ⊢
  exact (hb n).trans_lt hn

theorem average_difference
    (hf : ∀ w : ∀ n, Ω n, Tendsto (fun n => F n (w n)-G n (w n)) atTop (𝓝 0))
    (hg : Tendsto (fun n => 𝔼 u, G n u) atTop (𝓝 b)) :
    Tendsto (fun n => 𝔼 u, F n u) atTop (𝓝 b) := by
  have hu := average_zero (F:=fun n u => F n u-G n u) hf
  simpa only [Finset.expect_sub_distrib,sub_add_cancel,zero_add] using hu.add hg

theorem bounded_mul {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (-1:ℝ) 1)
    (hb : Tendsto b atTop (𝓝 0)) : Tendsto (fun n => a n * b n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Metric.tendsto_nhds.mp hb ε he] with n hn
  simp only [Real.dist_eq,sub_zero,abs_mul] at hn ⊢
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr (ha n))).trans_lt hn

#print axioms average_zero
#print axioms average_difference

end Observation
end
end Landau.Sharp
