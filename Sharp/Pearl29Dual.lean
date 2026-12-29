module
public import Sharp.Pearl29Square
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
open scoped RealInnerProductSpace

/-- The distributional identity is needed only on polynomial tests. -/
structure Score (μ : Measure (Space d)) (k : Fin d) (q : Space d → ℝ) : Prop where
  mem : MemLp q 2 μ
  parts : ∀ ⦃n f⦄, Poly (d:=d) n f → (∫ x, q x*f x ∂μ) = -(∫ x, D k f x ∂μ)

def Residual (μ : Measure (Space d)) (k : Fin d) (z : Space d → ℝ) (r : ℝ) :=
  ∀ ⦃n f⦄, Poly (d:=d) n f →
    ((∫ x, D k f x ∂μ)+(∫ x, z x*f x ∂μ))^2 ≤ r*(∫ x, (f x)^2 ∂μ)

theorem duality [IsProbabilityMeasure μ] (hc : Lyre.Determinate d)
    (hm : Chime.Moments μ) (ht : Lyre.Light μ) (hp : MemLp p 2 μ) (hr : 0 ≤ r)
    (he : ∀ ⦃n f⦄, Poly (d:=d) n f →
      (∫ x, p x*f x ∂μ)^2 ≤ r*(∫ x, (f x)^2 ∂μ)) :
    (∫ x, (p x)^2 ∂μ) ≤ r := by
  let U := hp.toLp p
  let S := {V : Lp ℝ 2 μ | ⟪U,V⟫^2 ≤ r*‖V‖^2}
  have hs : IsClosed S :=
    isClosed_le ((continuous_const.inner continuous_id).pow 2)
      (continuous_const.mul (continuous_id.norm.pow 2))
  have hd : (Lyre.polys μ : Set (Lp ℝ 2 μ)) ⊆ S := by
    rintro V ⟨n,f,hf,hv⟩
    have hl := Lyre.poly_lp hm hf
    have hx : V = hl.toLp f := Lp.ext (hv.trans hl.coeFn_toLp.symm)
    have hh : ⟪U,V⟫ = ∫ x, p x*f x ∂μ := by
      refine (lp_mean _ _).value.symm.trans (integral_congr_ae ?_)
      filter_upwards [hp.coeFn_toLp,hv] with x ha hb
      change U x = p x at ha
      rw [ha,hb]
    change ⟪U,V⟫^2 ≤ r*‖V‖^2
    rw [hh,hx,toLp_norm_sq]
    exact he hf
  have ha : ⟪U,U⟫^2 ≤ r*‖U‖^2 :=
    closure_minimal hd hs (Lyre.dense hc hm ht hp)
  rw [real_inner_self_eq_norm_sq] at ha
  rw [← toLp_norm_sq hp]
  change ‖U‖^2 ≤ r
  by_contra! hh
  exact (mul_lt_mul_of_pos_right hh (hr.trans_lt hh)).not_ge (by rwa [← sq])

theorem Score.close [IsProbabilityMeasure μ] (h : Score μ k q)
    (hc : Lyre.Determinate d) (hm : Chime.Moments μ) (ht : Lyre.Light μ)
    (hz : Poly n z) (hr : 0 ≤ r) (he : Residual μ k z r) :
    (∫ x, (q x-z x)^2 ∂μ) ≤ r := by
  refine duality hc hm ht (p:=fun x => q x-z x) (h.mem.sub (Lyre.poly_lp hm hz)) hr ?_
  intro m f hf
  have hl : Integrable (fun x => q x*f x) μ := h.mem.integrable_mul (Lyre.poly_lp hm hf)
  simp only [sub_mul]
  rw [integral_sub hl (hm (hz.mul hf)),h.parts hf,show ∀ a b : ℝ, -a-b = -(a+b) by intros;ring,neg_sq]
  exact he hf

#print axioms Score.close

end Pearl
end
end Landau.Sharp
