module
public import Sharp.Vane29Sequence
public import Sharp.Lyre29Dense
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
open Landau.Dynamics
variable {A : Packet d} {m : ℕ}

theorem score_lp (h : Vane.Control A k c L B) : MemLp (A.score k) 2 A.prob :=
  h.proper.test_lp (h.proper.score_smooth A.Y k).continuous h.regular.moment

theorem parts (h : Vane.Control A k c L B) (hf : Poly n f) :
    (∫ x, A.score k x*f x ∂A.prob) = -(∫ x, D k f x ∂A.prob) := by
  have hp := h.proper
  have hs : ContDiff ℝ ∞ A.density := hp.smooth A.Y
  have hd : Density A.density := hp.dens A.Y
  obtain ⟨_,ha⟩ := h.some_bound
  have hm := Chime.moments ha
  have he : D k A.density = derivMass A.density (A.score k) := by
    unfold Packet.density Packet.score
    rw [hp.gradient]
    funext x
    simp only [hp.axial_value,hp.normal_derivative]
  have hi : Integrable (fun x => A.density x*f x) := hd.integrable_iff.mp (hm hf)
  have h₁ : Integrable (fun x => A.density x*(A.score k x*f x)) :=
    hd.integrable_iff.mp ((score_lp h).integrable_mul (Lyre.poly_lp hm hf))
  have h₂ : Integrable (fun x => A.density x * D k f x) := hd.integrable_iff.mp (hm (hf.dx k))
  have hx : D k (fun x => A.density x*f x) =
      fun x => A.density x*(A.score k x*f x)+A.density x*D k f x := by
    funext x
    rw [D_mul k x hs hf.smooth,he,derivMass,mul_assoc]
  have hh := (vanish_D k (hs.mul hf.smooth) hi).integral_zero
    (show Integrable (D k (fun x => A.density x*f x)) volume by rw [hx]; exact h₁.add h₂)
  rw [hx,integral_add h₁ h₂] at hh
  rw [show A.prob = densityMeasure A.density from rfl,hd.integral_formula,hd.integral_formula]
  exact eq_neg_of_add_eq_zero_left hh

theorem test_error (h : Vane.Control A k c L B) (hf : Poly n f) (hz : Poly m z)
    (he : Bound (loss A.density (A.score k) z) r) :
    ((∫ x, D k f x ∂A.prob)+(∫ x, z x*f x ∂A.prob))^2 ≤
      r*(∫ x, (f x)^2 ∂A.prob) := by
  obtain ⟨_,ha⟩ := h.some_bound
  have hm := Chime.moments ha
  have huv := score_lp h
  have ht := Lyre.poly_lp hm hf
  have hx : MemLp (fun x => A.score k x-z x) 2 A.prob := huv.sub (Lyre.poly_lp hm hz)
  have hl := TiltMixed.pair_square hx ht
  have hu : (∫ x, (A.score k x-z x)^2 ∂A.prob) ≤ r := by
    rw [show A.prob = densityMeasure A.density from rfl,(show Density A.density from h.proper.dens A.Y).integral_formula]
    exact he.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (integral_nonneg fun _ => sq_nonneg _))
  refine le_trans (le_of_eq ?_) hl
  simp only [sub_mul]
  rw [integral_sub (show Integrable (fun x => A.score k x*f x) A.prob from huv.integrable_mul ht)
    (hm (hz.mul hf)),parts h hf]
  ring

#print axioms parts
#print axioms test_error

end Pearl
end
end Landau.Sharp
