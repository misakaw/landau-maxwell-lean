module
public import Sharp.Response28Moments
public import Sharp.BlurTrace28
public import Sharp.Ray28Path
public import Sharp.Weight28Ready
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk Landau.Velocity.Atom
open MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Dual
namespace Ray

variable {d : ℕ} [NeZero d] {μ : Measure (Space d)}
  {z v : Space d} {t a r : ℝ}

private theorem tag_linear_mean (hd : 2 ≤ d) (hs : Standard μ)
    (z b : Space d) (t : ℝ) (ht : 0 ≤ t) :
    pairing (tagLaw μ z 1 t) (fun x => ∑ i, b i * x i) =
      Real.exp (-2*t) * ∑ i, b i * z i := by
  let ν : Curve d := tagLaw μ z 1
  have hlaw : LinearLaw (prescribed μ) ν := by
    simpa only [ν] using HighLaw28.tagLaw_linear hd μ z hs
  have hz0 : ν 0 = Measure.dirac z := by
    change (Landau.Velocity.Walk.physical μ).curve (Measure.dirac z) 1 0 = _
    exact System.curve_zero _ _
  have hmean : Mean (ν t) (∑ i, b i * (Real.exp (-2*t)*z i))
      (fun x => ∑ i, b i * x i) := by
    apply Mean.univ
    intro i
    exact (Blur.first hs hlaw hz0 ht i).scale (b i)
  calc
    pairing (tagLaw μ z 1 t) (fun x => ∑ i, b i * x i) =
        ∑ i, b i * (Real.exp (-2*t)*z i) := by
          simpa [pairing, ν] using hmean.value
    _ = Real.exp (-2*t) * ∑ i, b i*z i := by
      calc
        ∑ i, b i * (Real.exp (-2*t)*z i) = ∑ i, Real.exp (-2*t)*(b i*z i) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = Real.exp (-2*t) * ∑ i, b i*z i := by rw [Finset.mul_sum]

theorem change_linear_response (hd : 2 ≤ d) (hs : Standard μ)
    (b : Space d) (z v : Space d) (t r : ℝ) (ht : 0 ≤ t) :
    change μ z v t (fun x => ∑ i, b i*x i) r =
      r * Real.exp (-2*t) * ∑ i, b i*v i := by
  let f : Space d → ℝ := fun x => ∑ i, b i*x i
  have hp := tag_linear_mean hd hs (z+r • v) b t ht
  have hm := tag_linear_mean hd hs (z+(-r) • v) b t ht
  have hchange : change μ z v t f r =
      (pairing (tagLaw μ (z+r • v) 1 t) f -
        pairing (tagLaw μ (z+(-r) • v) 1 t) f)/2 := by
    simp [change, expect, pairing, f, sub_eq_add_neg]
  rw [hchange, hp, hm]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    (Real.exp (-2*t) * ∑ i, b i * (z i+r*v i) -
        Real.exp (-2*t) * ∑ i, b i * (z i+(-r)*v i))/2 =
      Real.exp (-2*t) *
        ((∑ i, b i * (z i+r*v i) - ∑ i, b i * (z i+(-r)*v i))/2) := by ring
    _ = r * Real.exp (-2*t) * ∑ i, b i*v i := by
      have hsum : (∑ i, b i*(z i+r*v i)) - (∑ i, b i*(z i+(-r)*v i)) =
          2*r*∑ i, b i*v i := by
        calc
          _ = ∑ i, (b i*(z i+r*v i)-b i*(z i+(-r)*v i)) := by
            rw [Finset.sum_sub_distrib]
          _ = ∑ i, 2*r*(b i*v i) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
          _ = 2*r*∑ i, b i*v i := by rw [Finset.mul_sum]
      rw [hsum]
      ring

private theorem change_add (hr : Rich μ) (ht : 0 ≤ t)
    {n m : ℕ} {f g : Space d → ℝ} (hf : Poly n f) (hg : Poly m g) (r : ℝ) :
    change μ z v t (fun x => f x+g x) r =
      change μ z v t f r + change μ z v t g r := by
  have hposf := (hr.law (z+r • v)).integrable hf t ht
  have hposg := (hr.law (z+r • v)).integrable hg t ht
  have hnegf := (hr.law (z+(-r) • v)).integrable hf t ht
  have hnegg := (hr.law (z+(-r) • v)).integrable hg t ht
  unfold change expect
  rw [integral_add hposf hposg, integral_add hnegf hnegg]
  ring

private theorem change_smul (hr : Rich μ) (ht : 0 ≤ t)
    {n : ℕ} {f : Space d → ℝ} (hf : Poly n f) (c r : ℝ) :
    change μ z v t (fun x => c*f x) r = c*change μ z v t f r := by
  have hpos := (hr.law (z+r • v)).integrable hf t ht
  have hneg := (hr.law (z+(-r) • v)).integrable hf t ht
  unfold change expect
  rw [integral_const_mul, integral_const_mul]
  ring

theorem action_add (E : Experiment d) (hd : 2 ≤ d) (hs : Standard μ)
    (hr : Rich μ) (ht : 0 ≤ t) {n m : ℕ} {f g : Space d → ℝ}
    (hf : Poly n f) (hg : Poly m g) :
    action μ z v t (fun x => f x+g x) = action μ z v t f + action μ z v t g := by
  have hsum : Poly (max n m) (fun x => f x+g x) :=
    (hf.mono (le_max_left _ _)).add (hg.mono (le_max_right _ _))
  have hA := action_deriv E hd hs hr ht z v hsum
  have hF := action_deriv E hd hs hr ht z v hf
  have hG := action_deriv E hd hs hr ht z v hg
  have hsumD : HasDerivAt (fun r => change μ z v t f r + change μ z v t g r)
      (action μ z v t f + action μ z v t g) 0 := hF.add hG
  have hsumD' : HasDerivAt (fun r => change μ z v t (fun x => f x+g x) r)
      (action μ z v t f + action μ z v t g) 0 :=
    hsumD.congr_of_eventuallyEq (Filter.Eventually.of_forall
      (fun r => change_add hr ht hf hg r))
  calc
    action μ z v t (fun x => f x+g x) =
        deriv (fun r => change μ z v t (fun x => f x+g x) r) 0 := hA.deriv.symm
    _ = action μ z v t f + action μ z v t g := hsumD'.deriv

theorem action_smul (E : Experiment d) (hd : 2 ≤ d) (hs : Standard μ)
    (hr : Rich μ) (ht : 0 ≤ t) {n : ℕ} {f : Space d → ℝ}
    (hf : Poly n f) (c : ℝ) :
    action μ z v t (fun x => c*f x) = c*action μ z v t f := by
  have hsmul : Poly n (fun x => c*f x) := hf.smul c
  have hA := action_deriv E hd hs hr ht z v hsmul
  have hF := action_deriv E hd hs hr ht z v hf
  have hD : HasDerivAt (fun r => c*change μ z v t f r)
      (c*action μ z v t f) 0 := hF.const_mul c
  have hD' : HasDerivAt (fun r => change μ z v t (fun x => c*f x) r)
      (c*action μ z v t f) 0 :=
    hD.congr_of_eventuallyEq (Filter.Eventually.of_forall
      (fun r => change_smul hr ht hf c r))
  calc
    action μ z v t (fun x => c*f x) =
        deriv (fun r => change μ z v t (fun x => c*f x) r) 0 := hA.deriv.symm
    _ = c*action μ z v t f := hD'.deriv

private theorem change_quad_scale (E : Experiment d) (hd : 2 ≤ d) (hs : Standard μ)
    (hr : Rich μ) (ht : 0 ≤ t) (q : Space d) (r : ℝ) :
    change μ z v t (quad q) r = r*change μ z v t (quad q) 1 := by
  rcases ht.eq_or_lt with ht0 | htpos
  · subst t
    unfold change
    rw [expect_zero, expect_zero, expect_zero, expect_zero]
    rw [← mul_div_assoc]
    congr 1
    exact odd_quad z v q r
  · exact linear_quad E hd hs hr htpos z v q r

theorem action_quadratic (E : Experiment d) (hd : 2 ≤ d) (hs : Standard μ)
    (hr : Rich μ) (ht : 0 ≤ t) (q : Space d) :
    action μ z v t (quad q) = ∑ i, q i*J z v t i := by
  have hpoly := quad_poly q
  have hA := action_deriv E hd hs hr ht z v hpoly
  let C : ℝ := change μ z v t (quad q) 1
  have hC : HasDerivAt (fun r => r*C) C 0 :=
    by simpa using (hasDerivAt_id' (0:ℝ)).mul_const C
  have hC' : HasDerivAt (fun r => change μ z v t (quad q) r) C 0 :=
    hC.congr_of_eventuallyEq (Filter.Eventually.of_forall
      (fun r => change_quad_scale E hd hs hr ht q r))
  calc
    action μ z v t (quad q) = deriv (fun r => change μ z v t (quad q) r) 0 := hA.deriv.symm
    _ = C := hC'.deriv
    _ = ∑ i, q i*J z v t i := change_quad_eq_J hd hs hr z v q t ht

theorem action_linear (E : Experiment d) (hd : 2 ≤ d) (hs : Standard μ)
    (hr : Rich μ)
    (b : Space d) (z v : Space d) (t : ℝ) (ht : 0 ≤ t) :
    action μ z v t (fun x => ∑ i, b i*x i) =
      Real.exp (-2*t) * ∑ i, b i*v i := by
  let f : Space d → ℝ := fun x => ∑ i, b i*x i
  have hpoly : Poly 2 f := by
    dsimp [f]
    exact Poly.sum Finset.univ (fun i hi =>
      ((Poly.variable i).smul (b i)).mono (by omega))
  have hA := action_deriv E hd hs hr ht z v hpoly
  let C : ℝ := Real.exp (-2*t) * ∑ i, b i*v i
  have hC : HasDerivAt (fun r => r*C) C 0 :=
    by simpa using (hasDerivAt_id' (0:ℝ)).mul_const C
  have hC' : HasDerivAt (fun r => change μ z v t f r) C 0 :=
    hC.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by
      change change μ z v t (fun x => ∑ i, b i*x i) r = r*C
      simpa [C, mul_assoc] using change_linear_response hd hs b z v t r ht)
  calc
    action μ z v t f = deriv (fun r => change μ z v t f r) 0 := hA.deriv.symm
    _ = C := hC'.deriv
    _ = Real.exp (-2*t) * ∑ i, b i*v i := rfl

end Ray
end Dual
end
end Landau.Sharp
