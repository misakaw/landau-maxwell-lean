module
public import Sharp.Pivot28Scalar
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Prompt.Pivot
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

variable {f : ℝ → ℝ} {A B ε : ℝ}

/-- Quadratic comparison. A nonnegative damping term may be discarded
only where the function itself is nonnegative. -/
theorem compare (ha : 0 ≤ a) (hs : a ≤ s) (hA : 0 ≤ A) (hB : 0 ≤ B) (he : 0 < ε)
    (h₀ : f a ≤ ε) (hc : ContinuousOn f (Icc a s))
    (hd : ∀ u ∈ Ico a s, ∃ D, HasDerivAt f D u ∧ (0 ≤ f u → D ≤ A+2*B*u)) :
    f s ≤ A*s+B*s^2+ε*(1+s) := by
  let g : ℝ → ℝ := fun u => A*u+B*u^2+ε*(1+u)
  have hg (u : ℝ) : HasDerivAt g (A+2*B*u+ε) u := by
    have hd' := hasDerivAt_id' u
    apply HasDerivAt.congr_deriv (((hd'.const_mul A).add
      ((hd'.pow 2).const_mul B)).add ((hd'.const_add 1).const_mul ε))
    ring
  have hda : ∀ u ∈ Ico a s, HasDerivWithinAt f (deriv f u) (Ici u) u := by
    intro u hu
    obtain ⟨D,hD,_⟩ := hd u hu
    rw [hD.deriv]
    exact hD.hasDerivWithinAt
  have hq : f a ≤ g a := by
    apply h₀.trans
    unfold g
    linarith only [mul_nonneg hA ha,mul_nonneg hB (sq_nonneg a),mul_nonneg he.le ha]
  refine image_le_of_deriv_right_lt_deriv_boundary hc hda hq hg ?_ (right_mem_Icc.mpr hs)
  intro u hu hf
  have hu' := ha.trans hu.1
  obtain ⟨D,hD,hb⟩ := hd u hu
  have hn : 0 ≤ f u := by rw [hf];unfold g;positivity
  rw [hD.deriv]
  exact lt_add_of_le_of_pos (hb hn) he

/-- The right limit need only be bounded from above. -/
theorem from_zero (hs : 0 < s) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₀ : ∀ e : ℝ, 0 < e → ∀ᶠ u in 𝓝[>] (0 : ℝ), f u ≤ e)
    (hc : ContinuousOn f (Ioc 0 s))
    (hd : ∀ u ∈ Ioo 0 s, ∃ D, HasDerivAt f D u ∧ (0 ≤ f u → D ≤ A+2*B*u)) :
    f s ≤ A*s+B*s^2 := by
  by_contra! hh
  let ε := (f s-(A*s+B*s^2))/(2*(1+s))
  have he : 0 < ε := div_pos (sub_pos.mpr hh) (by positivity)
  have ha : ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioo 0 s := Ioo_mem_nhdsGT hs
  obtain ⟨a,⟨ha,has⟩,h₀'⟩ := (ha.and (h₀ ε he)).exists
  have hb := compare ha.le has.le hA hB he h₀'
    (hc.mono fun u hu => ⟨ha.trans_le hu.1,hu.2⟩)
    (fun u hu => hd u ⟨ha.trans_le hu.1,hu.2⟩)
  have heq : ε * (2*(1+s)) = f s - (A*s+B*s^2) := by
    exact div_mul_cancel₀ _ (by positivity)
  linarith only [heq,hb,hh]

theorem on_unit (hA : 0 ≤ A) (h₀ : f 0 ≤ 0) (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ u ∈ Ico (0:ℝ) 1, ∃ D, HasDerivAt f D u ∧ (0 ≤ f u → D ≤ A)) :
    f 1 ≤ A := by
  by_contra! hh
  have he : 0 < (f 1-A)/4 := by linarith only [hh]
  have hq := compare le_rfl zero_le_one hA (le_refl 0) he (h₀.trans he.le) hc
    (by simpa using hd)
  linarith only [hh,hq]

#print axioms from_zero
#print axioms on_unit

end Prompt.Pivot

end Dual

end
end Landau.Sharp
