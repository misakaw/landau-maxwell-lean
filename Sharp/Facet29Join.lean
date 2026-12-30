module
public import Sharp.Facet29Eval
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Facet

open Crate (Quota)
open Digits.Vector (Expr)
open Quarry (Index Param)
open Market (Window box)
variable {j t v r s : ℝ}

open Set
variable {Z Zd C₀ C₀d : ℝ}

private theorem lift {e : Expr} {a b : Quota} (he : e.eval 0 j t v = r)
    (hr : |r| ≤ a.val) (hs : |s-r| ≤ b.val) :
    Pair.Tracks j t v ⟨e,a,b⟩ s := by
  simp only [Pair.Tracks,Pair.val,he]
  exact ⟨hr,hs⟩

theorem matching (hj : j ∈ Icc (0:ℝ) (1/3)) (hs : s ∈ Icc (0:ℝ) (103/1000))
    (hv : v ∈ Icc (0:ℝ) (1/8)) (h : s=t*(1-8*v)) (hb : Bounds j s Z Zd C₀ C₀d) :
    Matching j t v chart (exactData j s v Z Zd C₀ C₀d) := by
  obtain ⟨hz,hzd,hc,hcd⟩ := nominal hj hs
  have h₁ : Expr.eval 0 j t v 1 = 1 := by rw [Expr.eval_val]; norm_num
  have h₂ : Expr.eval 0 j t v 2 = 2 := by rw [Expr.eval_val]; norm_num
  constructor <;> dsimp only [chart,exactData]
  · exact Pair.exact_val (by norm_num [Quota.val_one]) h₁
  · exact Pair.exact_val (by change |(2:ℝ)| ≤ (Quota.unit 2).val; norm_num [Quota.val_unit])
      h₂
  · exact Pair.exact_val (by norm_num [Quota.val,Quota.frac]) (by norm_num [h₂])
  · exact Pair.exact_val (by simpa [Quota.val,Quota.frac,abs_of_nonneg hj.1] using hj.2) rfl
  · exact Pair.exact_val (by simpa [Quota.val,Quota.frac,abs_of_nonneg hs.1] using hs.2)
      (eq_range.trans h.symm)
  · exact Pair.exact_val (by simpa [Quota.val,Quota.frac,abs_of_nonneg hv.1] using hv.2) rfl
  · apply lift (z_eval h)
    · simpa [Quota.val,Quota.frac] using hz
    simpa [Quota.val,Quota.frac] using hb.Zbound
  · apply lift (zd_eval h)
    · simpa [Quota.val,Quota.frac] using hzd
    simpa [Quota.val,Quota.frac] using hb.Zdbound
  · apply lift (c_eval h)
    · simpa [Quota.val,Quota.frac] using hc
    simpa [Quota.val,Quota.frac] using hb.Cbound
  · apply lift (cd_eval h)
    · simpa [Quota.val,Quota.frac] using hcd
    simpa [Quota.val,Quota.frac] using hb.Cdbound

#print axioms matching

end Facet
end
end Landau.Sharp
