module
public import Sharp.Lift29HotSigned
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat
namespace Hot
open Turn
variable {d n m : ℕ} {x z M p : Space d} {f g : Scalar d} {i j k : Fin d}
  {ν : Curve d} {μ : Measure (Space d)} {t s a b T r P l c v u : ℝ}

theorem test_square {W : Form d} (hw : Capacity μ W r)
    (hf : Poly n f) (a : ℝ) :
    0 ≤ (∫ x, (f x)^2 ∂μ) + 2*a*W f + a^2*r := by
  by_cases ha : a = 0
  · simp only [ha,mul_zero,zero_mul,zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero]
    exact integral_nonneg fun _ => sq_nonneg _
  have hh := hw (hf.smul (1/a)) 1 one_pos
  simp only [div_one,one_mul,form_mul,mul_pow,integral_const_mul,div_pow] at hh
  have hh' := mul_nonneg (sq_nonneg a) hh
  simp only [mul_add,← mul_assoc,one_pow] at hh'
  field_simp at hh'
  linarith only [hh']

theorem smooth_square [IsProbabilityMeasure μ] {W : Form d} (h : Tails μ) (hd : Detect μ)
    (hu : Represented W μ) (hw : Capacity μ W r) (hf : ContDiff ℝ ∞ f)
    (hm : ∀ c, MemLp (X c f) 2 μ) (k : Fin d) (a : ℝ) :
    0 ≤ (∫ x, (D k f x)^2 ∂μ) + 2*a*W (D k f) + a^2*r := by
  obtain ⟨E,hE⟩ := hu
  let Y : Bundle μ → Lp ℝ 2 μ := fun p => p (.inl k)
  have hy : Continuous Y := PiLp.continuous_apply _ _ _
  let R := fun p : Bundle μ => ‖Y p‖^2 + 2*a*E (Y p) + a^2*r
  have hr : Continuous R := (hy.norm.pow 2 |>.add
      (continuous_const.mul (E.continuous.comp hy))).add continuous_const
  have hs : (span μ : Set (Bundle μ)) ⊆ {p | 0 ≤ R p} := by
    rintro p ⟨n,g,hg,hp⟩
    have ht := h.lp (hg.dx k)
    have hp' : Y p = ht.toLp _ :=
      Lp.ext ((hp (.inl k)).trans ht.coeFn_toLp.symm)
    change 0 ≤ R p
    unfold R
    rw [hp',toLp_norm_sq,← hE _ ht]
    exact test_square hw (hg.dx k) a
  have hh : 0 ≤ R (strip hm) :=
    closure_minimal hs (isClosed_le continuous_const hr) (h.closure hd hf hm)
  have hmk : MemLp (D k f) 2 μ := hm (.inl k)
  have he : Y (strip hm) = hmk.toLp (D k f) := rfl
  unfold R at hh
  rw [he,toLp_norm_sq,← hE (D k f) hmk] at hh
  exact hh

#print axioms smooth_square

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
