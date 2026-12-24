module

public import SemanticAudit.Average
public import SemanticAudit.Spatial
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

@[expose] public section

/-! A coordinate shift gives the divergence of the averaged kernel without any limit under the integral. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

namespace Spatial

theorem a_diag (v : V d) (i : Fin d) :
    a v i i = (∑ j ∈ Finset.univ.erase i, v j * v j) / ((d:ℝ)-1) := by
  simp only [a,lengthSq,ite_true,mul_one]
  rw [← Finset.sum_erase_add Finset.univ (fun j => v j * v j) (Finset.mem_univ i),
    add_sub_cancel_right]

theorem shift_entry (v w : V d) (i j : Fin d) (s : ℝ) :
    a (v + s • Pi.single j 1 - w) i j =
      a (v-w) i j - s * (if j = i then 0 else (v i - w i) / ((d:ℝ)-1)) := by
  by_cases he : i = j
  · subst j
    rw [a_diag,a_diag,ite_eq_left rfl,mul_zero,sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
      Pi.single_eq_of_ne (Finset.mem_erase.mp hk).1,smul_zero,add_zero]
  · simp only [a,he,Ne.symm he,ite_false,mul_zero,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
      Pi.single_eq_of_ne he,Pi.single_eq_same,add_zero,smul_eq_mul,mul_one]
    ring

theorem shift_average (hh : Admissible h) (v : V d) (i j : Fin d) (s : ℝ) :
    adiff h i j (v + s • Pi.single j 1) =
      adiff h i j v - s * (if j = i then 0 else adrift h i v / ((d:ℝ)-1)) := by
  by_cases hij : j = i
  · simp only [adiff, shift_entry,hij,ite_true,mul_zero,sub_zero]
  let q := (d:ℝ)-1
  have ht : Integrable (fun w => s * (((v i - w i) * h w) / q)) :=
    ((adrift_integrable hh i v).div_const _).const_mul _
  have hp : (fun w => a (v + s • Pi.single j 1 - w) i j * h w) =
      fun w => a (v-w) i j * h w - s * (((v i - w i) * h w) / q) := by
    funext w
    rw [shift_entry, ite_eq_right hij]
    unfold q
    ring
  unfold adiff
  rw [hp, integral_sub (adiff_integrable hh i j v) ht, integral_const_mul, integral_div,
    ite_eq_right hij]
  rfl

theorem divergence (hd : 2 ≤ d) (hh : Admissible h)
    (hs : ∀ i j, ContDiff ℝ ∞ (adiff h i j)) (i : Fin d) (v : V d) :
    (∑ j, derivAt j (adiff h i j) v) = -adrift h i v := by
  let c := adrift h i v / ((d:ℝ)-1)
  have he (j : Fin d) :
      derivAt j (adiff h i j) v = (if j = i then c else 0) - c := by
    have hl := ((hs i j).differentiable (by simp) v).hasFDerivAt.hasLineDerivAt (Pi.single j 1)
    let r := if j = i then 0 else c
    have hr := ((hasDerivAt_id' (0:ℝ)).mul_const r).const_sub (adiff h i j v)
    have hl' : HasDerivAt (fun s : ℝ => adiff h i j (v + s • Pi.single j 1))
        (-(1*r)) 0 :=
      hr.congr_of_eventuallyEq (Eventually.of_forall fun s => shift_average hh v i j s)
    rw [derivAt, HasLineDerivAt.unique hl hl']
    by_cases he : j = i <;> simp [r,he]
  have hp : 0 < (d:ℝ)-1 := by
    have : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  simp only [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  unfold c
  field_simp
  ring

end Spatial
theorem coefficients (hd : 2 ≤ d) (hh : Admissible h) : Coefficients h :=
  ⟨adiff_integrable hh,adrift_integrable hh,adiff_smooth hh,adrift_smooth hh,
    Spatial.divergence hd hh (adiff_smooth hh)⟩

theorem adiff_div (hd : 2 ≤ d) (hh : Admissible h) (i : Fin d) (v : V d) :
    (∑ j, derivAt j (adiff h i j) v) = -adrift h i v :=
  (coefficients hd hh).div i v

theorem classical_pairing (hd : 2 ≤ d) (hh : Admissible h) (hs : ContDiff ℝ 2 h)
    {φ : V d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    pairing (strongOp h) φ = B φ h :=
  Spatial.strong_pairing (coefficients hd hh) hh hs hφ hc

end
end Article
