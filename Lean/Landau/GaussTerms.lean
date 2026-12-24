module

public import Landau.Gaussian

@[expose] public section

/-!
# Polynomial multiples and derivatives of Gaussians

A small inductive class is enough for the convolution calculation. Its
members are smooth, integrable and bounded, as is every derivative.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {d : ℕ} {s : ℝ} {f g : Space d → ℝ}

/-- Finite linear combinations of polynomial multiples of Gaussian densities. -/
inductive GaussTerm : (Space d → ℝ) → Prop
  | normal {s : ℝ} (hs : 0 < s) : GaussTerm (gauss s)
  | plus {f g : Space d → ℝ} (hf : GaussTerm f) (hg : GaussTerm g) : GaussTerm (fun x => f x + g x)
  | scale (c : ℝ) {f : Space d → ℝ} (hf : GaussTerm f) : GaussTerm (fun x => c * f x)
  | coord (i : Fin d) {f : Space d → ℝ} (hf : GaussTerm f) : GaussTerm (fun x => x i * f x)

theorem integrable_radial_exp (d : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Space d => Real.exp (-a*r2 x)) := by
  have he : (fun x : Space d => Real.exp (-a*r2 x)) =
      fun x => ∏ i, Real.exp (-a * (x i)^2) := by
    funext x
    rw [← Real.exp_sum,← Finset.mul_sum]
    rfl
  rw [he]
  exact Integrable.fintype_prod (f := fun _ : Fin d => fun x : ℝ => Real.exp (-a*x^2))
    (μ := fun _ => volume) (fun _ => integrable_exp_neg_mul_sq ha)

theorem coord_exp (i : Fin d) (x : Space d) {a : ℝ} (ha : 0 < a) :
    |x i| ≤ (1+1/a)*Real.exp (a*r2 x) := by
  have h₁ := Real.add_one_le_exp (a*r2 x)
  have hp := r2_nonneg x
  have h₂ : 1 ≤ Real.exp (a*r2 x) :=
    Real.one_le_exp_iff.mpr (mul_nonneg ha.le hp)
  have h₃ : r2 x ≤ 1/a * Real.exp (a*r2 x) := by
    rw [one_div,← div_eq_inv_mul,le_div_iff₀ ha]
    linarith only [h₁]
  rw [add_mul,one_mul]
  exact (coord_bound i x).trans (add_le_add h₂ h₃)

namespace GaussTerm
variable (h : GaussTerm f)
include h

theorem smooth : ContDiff ℝ ∞ f := by
  induction h with
  | normal => exact smooth_gauss _
  | plus _ _ h₁ h₂ => exact h₁.add h₂
  | scale c _ h₁ => exact contDiff_const.mul h₁
  | coord i _ h₁ => exact (contDiff_apply ℝ (fun _ : Fin d => ℝ) i).mul h₁

theorem partialD (i : Fin d) : GaussTerm (D i f) := by
  induction h with
  | @normal s hs =>
    have he : D i (gauss s) = fun x => (-(1/s)) * (x i * gauss s x) :=
      funext fun x => by rw [D_gauss]; ring
    rw [he]
    exact ((normal hs).coord i).scale _
  | @plus f g hf hg h₁ h₂ =>
    rw [show D i (fun x => f x + g x) = fun x => D i f x + D i g x from
      funext fun x => D_add i x hf.smooth hg.smooth]
    exact h₁.plus h₂
  | @scale c f hf h₁ =>
    have he : D i (fun x => c * f x) = fun x => c * D i f x :=
      funext fun x => by rw [D_mul i x contDiff_const hf.smooth,D_const,zero_mul,zero_add]
    rw [he]
    exact h₁.scale _
  | @coord j f hf h₁ =>
    have he : D i (fun x => x j * f x) = fun x =>
        (if i = j then 1 else 0 : ℝ) * f x + x j * D i f x :=
      funext fun x => by rw [D_mul i x (by fun_prop) hf.smooth,D_coord]
    rw [he]
    exact (hf.scale _).plus (h₁.coord j)

theorem minus (hg : GaussTerm g) : GaussTerm (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.plus (hg.scale (-1))

theorem spin (i j : Fin d) : GaussTerm (rot i j f) :=
  ((h.partialD j).coord i).minus ((h.partialD i).coord j)

theorem bound : ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * Real.exp (-a*r2 x) := by
  induction h with
  | @normal s hs =>
    refine ⟨(2*s)⁻¹,(Real.sqrt (Real.pi * (2*s)))⁻¹ ^ d,by positivity,by positivity,fun x => ?_⟩
    rw [Real.norm_eq_abs,abs_of_pos (gauss_pos _ hs)]
    unfold gauss
    rw [show -r2 x/(2*s) = -(2*s)⁻¹*r2 x by ring]
  | @plus f g _ _ h₁ h₂ =>
    obtain ⟨a,C,ha,hC,hf⟩ := h₁
    obtain ⟨b,K,hb,hK,hg⟩ := h₂
    refine ⟨min a b,C+K,by positivity,by positivity,fun x => ?_⟩
    rw [add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((hf x).trans ?_) ((hg x).trans ?_))
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left a b)) (r2_nonneg x))) hC
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right a b)) (r2_nonneg x))) hK
  | @scale c f _ h₁ =>
    obtain ⟨a,C,ha,hC,hf⟩ := h₁
    refine ⟨a,‖c‖*C,ha,by positivity,fun x => ?_⟩
    rw [norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf x) (norm_nonneg c)
  | @coord i f _ h₁ =>
    obtain ⟨a,C,ha,hC,hf⟩ := h₁
    refine ⟨a/2,(1+1/(a/2))*C,by positivity,by positivity,fun x => ?_⟩
    rw [norm_mul,Real.norm_eq_abs (x i)]
    have hx := coord_exp i x (show 0 < a/2 by positivity)
    refine (mul_le_mul hx (hf x) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm,← Real.exp_add]
    rw [show a/2*r2 x + -a*r2 x = -(a/2)*r2 x by ring]

theorem bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨a,C,ha,hC,hf⟩ := h.bound
  exact ⟨C,hC,fun x => (hf x).trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (r2_nonneg x))))⟩

theorem integrable : Integrable f := by
  obtain ⟨a,C,ha,_,hf⟩ := h.bound
  exact ((integrable_radial_exp d ha).const_mul C).mono'
    h.smooth.continuous.aestronglyMeasurable (ae_of_all _ hf)

theorem affine_integrable (μ : Measure (Space d)) [IsFiniteMeasure μ] (x : Space d) (r : ℝ) :
    Integrable (fun y => f (x-r • y)) μ := by
  obtain ⟨C,_,hC⟩ := h.bounded
  exact (integrable_const C).mono' (h.smooth.continuous.comp
    (show Continuous (fun y => x-r • y) by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun _ => hC _)

end GaussTerm
end
end Landau.Velocity
