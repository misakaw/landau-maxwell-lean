module
public import Sharp.Seed29Wick
public import Sharp.Chime29Moment
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Seed
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open March (Readout)
open Flex (Mat)
open scoped Matrix
variable {n m : ℕ} {f g : Space d → ℝ} {U : Readout d}
    {A B Q : Mat d} {Y a : Space d} {i j k : Fin d}
open Flex

theorem integrable_normal (hQ : Q.PosDef) (Y : Space d) (hf : Poly n f) :
    Integrable (fun x => normal Q Y x*f x) volume :=
  integrable_product_of_envelope_growthD (gaussian_normal_hasEnvelopeD hQ Y)
    (Chime.poly_growth hf) ((normal_smooth Q Y).mul hf.smooth).continuous.aestronglyMeasurable

def gaussian (Y : Space d) (hQ : Q.PosDef) : Readout d where
  eval f := ∫ x, normal Q Y x*f x
  add := by
    intro n f g hf hg
    simp only [mul_add]
    exact integral_add (integrable_normal hQ Y hf) (integrable_normal hQ Y hg)
  mul := by
    intro n f hf c
    simp_rw [mul_left_comm (normal Q Y _) c,integral_const_mul]

theorem score_poly (Q : Mat d) (Y : Space d) (i : Fin d) :
    Poly 1 (fun x => score Q Y x i) := by
  exact Poly.sum (F:=fun j x => Q⁻¹ i j * (x j - Y j)) Finset.univ fun j _ =>
    ((Poly.variable j).sub (Poly.const 1 (Y j))).smul _

theorem gaussian_ibp (hQ : Q.PosDef) (Y : Space d) (hf : Poly n f) (j : Fin d) :
    (gaussian Y hQ).eval (D j f) =
      (gaussian Y hQ).eval (fun x => score Q Y x j * f x) := by
  have hr : Sway.Proper (fun _ : Fin 1 => 1) (fun _ => Q) :=
    ⟨fun _ => zero_le_one,by simp,fun _ => hQ⟩
  have hd (x) : D j (normal Q Y) x = -(normal Q Y x * score Q Y x j) :=
    (hr.regular (fun _ => Y)).gradient 0 j x
  have hg := (normal_smooth Q Y).mul hf.smooth
  have hi := integrable_normal hQ Y hf
  have h₁ := integrable_normal hQ Y (hf.dx j)
  have h₂ := integrable_normal hQ Y ((score_poly Q Y j).mul hf)
  have he : D j (fun x => normal Q Y x*f x) =
      fun x => normal Q Y x*D j f x-normal Q Y x*(score Q Y x j*f x) := by
    funext x
    rw [D_mul j x (normal_smooth Q Y) hf.smooth,hd]
    ring
  have hh := (vanish_D j hg hi).integral_zero
    (show Integrable (D j (fun x => normal Q Y x*f x)) volume by rw [he]; exact h₁.sub h₂)
  rw [he,integral_sub h₁ h₂] at hh
  exact sub_eq_zero.mp hh

theorem gaussian_wick (hQ : Q.PosDef) (Y : Space d) : Wick (gaussian Y hQ) Y Q := by
  refine ⟨?_,?_⟩
  · intro c
    change (∫ x, normal Q Y x*c) = c
    rw [integral_mul_const,normal_integral hQ,one_mul]
  intro n f hf i
  let R := gaussian Y hQ
  have he : (fun x => x i*f x) =
      (fun x => Y i*f x + ∑ j, Q i j * (score Q Y x j*f x)) := by
    funext x
    have hx : Q *ᵥ score Q Y x = x-Y := by
      rw [score,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQ.det_pos.ne'),
        Matrix.one_mulVec]
    have hh : ∑ j, Q i j * score Q Y x j = x i-Y i := congrFun hx i
    simp only [← mul_assoc,← Finset.sum_mul,hh]
    ring
  have hp (j) := (score_poly Q Y j).mul hf
  change R.eval (fun x => x i*f x) = _
  rw [he,lin_add R (hf.smul _) (Poly.sum
    (F:=fun j x => Q i j * (score Q Y x j*f x)) _ (fun j _ => (hp j).smul _)),
    R.mul hf,lin_comb R _ hp]
  exact congrArg (Y i*R.eval f+·) (Finset.sum_congr rfl fun j _ =>
    congrArg (Q i j*·) (gaussian_ibp hQ Y hf j).symm)

#print axioms gaussian_ibp
#print axioms gaussian_wick

end Seed
end
end Landau.Sharp
