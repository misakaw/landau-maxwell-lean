module
public import Sharp.Slide28Branch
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

namespace Prompt.Slide
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

open Landau.Velocity.Walk

theorem high_ray {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ₀ : Measure (Space 3), Standard μ₀ →
      ∀ t : ℝ, 0 < t → t ≤ 1/2 → ∀ (k : Fin 3) (a : ℝ), A ≤ |a| →
      ∀ w : Space 3, w k = 0 → r2 w ≤ 1 → ∀ z, 0 ≤ z →
        deriv (Shift.branch μ₀ k t a w) z ≤ ε*z := by
  obtain ⟨E,_,_,_⟩ := universal_realization Early.h3
  obtain ⟨B,hB,hsm⟩ := Shift.regular_all Early.h3
  obtain ⟨u,R,h,η,hu,_,hh,hη,hd⟩ := Shift.witness hB hε
  obtain ⟨A,hA,hout⟩ := Align.outside 3 R hh hη
  refine ⟨A,hA,?_⟩
  intro ρ hρ t ht ht' k a ha w hw hw' z hz
  by_contra! he
  have hc := hsm ρ hρ k t ht ht' a w hw hw'
  obtain ⟨p,hp,hp'⟩ := hd _ _ _ hc z hz he
  have hi := Align.Comparison.large (Align.comparison Early.h3) E Early.h3 hρ ht ht' hw hw'
    (abs_pos.mp (hA.trans_le ha)) p h
  exact hp'.not_gt (hi.trans_lt (hout a ha p ⟨hu.le.trans hp.1,hp.2⟩))

theorem radial_slope (hn : Standard μ₀) (ht : 0 < t) (ht' : t ≤ 1/2)
    (k : Fin 3) (v : Space 3) :
    valueAt μ₀ t k v = Shift.raySize k t v *
      deriv (Shift.branch μ₀ k t (v k) (Shift.rayUnit (Shift.off k v))) (Shift.raySize k t v) := by
  let r := Shift.raySize k t v
  let f := Shift.branch μ₀ k t (v k) (Shift.rayUnit (Shift.off k v))
  obtain ⟨_,_,hsm⟩ := Shift.regular_all Early.h3
  have hf := hsm μ₀ hn k t ht ht' (v k) _ (Shift.rayUnit_axis k v) (Shift.rayUnit_sq _)
  have he : (fun s => f (s*r)) = Shift.dilation μ₀ k t v :=
    funext (Shift.branch_scale μ₀ k ht v)
  have hh : HasDerivAt f (deriv f (1*r)) ((fun s : ℝ => s*r) 1) := hf.growth _
  have hc := hh.comp 1 ((hasDerivAt_id' 1).mul_const r)
  change HasDerivAt (fun s => f (s*r)) (deriv f (1*r)*(1*r)) 1 at hc
  rw [he,one_mul] at hc
  exact hc.deriv.trans (mul_comm _ _)

theorem high_axis :
    ∃ A : ℝ, 0 < A ∧ ∀ μ₀ : Measure (Space 3), Standard μ₀ →
      ∀ t : ℝ, 0 < t → t ≤ 1/2 → ∀ (k : Fin 3) (v : Space 3), A ≤ |v k| →
        valueAt μ₀ t k v ≤ allowanceAt t k v := by
  obtain ⟨A,hA,hi⟩ := high_ray (by norm_num : (0:ℝ) < 1/24)
  refine ⟨A,hA,?_⟩
  intro ρ hρ t ht ht' k v hv
  rw [radial_slope hρ ht ht']
  have hr := Shift.raySize_nonneg k t v
  have hh := hi ρ hρ t ht ht' k (v k) hv _ (Shift.rayUnit_axis k v)
    (Shift.rayUnit_sq _) _ hr
  apply (mul_le_mul_of_nonneg_left hh hr).trans
  have hl : Axial.timeX t ≤ t := by
    unfold Axial.timeX
    linarith only [Real.add_one_le_exp (-t)]
  have hx := Axial.timeX_pos ht
  have he := div_le_div_of_nonneg_left (r2_nonneg (Shift.off k v)) hx hl
  rw [mul_left_comm,← sq,Shift.raySize_sq k ht v]
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 1/24)).trans ?_
  unfold allowanceAt factor
  field_simp
  nlinarith only [mul_nonneg hx.le (r2_nonneg (Shift.off k v))]

#print axioms high_axis

end Prompt.Slide

end Dual

end
end Landau.Sharp
