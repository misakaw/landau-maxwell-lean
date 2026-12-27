module
public import Sharp.ClockDeficit
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


theorem clock_quadratic (x y : Space d) (c : ℝ) :
    r2 (x+c • y) = clockDot x x + c^2 * clockDot y y + 2*c*clockDot x y := by
  unfold r2 clockDot
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring

variable [NeZero d]

/-- A separate calculation for each initial location. No compactness of
the support or moment of order greater than two enters the estimate. -/
theorem clock_section_bound (E : Experiment d) (hd : 2 ≤ d)
    (μ : Measure (Space d)) (z : Space d) (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    (∫ w, r2 (clockPosition E μ a (w,z) + c • clockPosition E μ b (w,z)) ∂E.P) ≤
        clockGram μ z a a + c^2 * clockGram μ z b b + 2*c*clockGram μ z a b := by
  let Y (u : ℝ) (x : Records d) := evalFrame ((clock_affine μ u).readFrame 1 x) z
  have hy (u : ℝ) : Cylinder (Y u) :=
    (((clock_affine μ u).frame_cylinder 1).pair (Cylinder.const z)).comp evalFrame_cont
  let F := fun x => r2 (Y a x + c • Y b x)
  have hf : Cylinder F := ((hy a).plus ((Cylinder.const c).smul (hy b))).comp
    (T := r2) smooth_r2.continuous
  have hu := ((clockProduct_limit hd μ z ha ha).add
    ((clockProduct_limit hd μ z hb hb).const_mul (c^2))).add
      ((clockProduct_limit hd μ z ha hb).const_mul (2*c))
  refine (E.bound hf (fun _ => r2_nonneg _) hu (Eventually.of_forall fun n => ?_)).2
  let X := clockSample μ z a n (n+1)
  let Z := clockSample μ z b n (n+1)
  have hp : Past (n+1) (fun w => (X w,Z w)) :=
    (iterate_past _ _ _).pair (iterate_past _ _ _)
  have ht : tick n 1 = n+1 := grid_end zero_lt_one n
  have he (w : Seed d) : F (record n w) = r2 (X w + c • Z w) := by
    simp only [F,Y,System.Affine.frame_sample,ht,X,Z,clockSample]
  simp_rw [he]
  refine ⟨(hp.comp (fun p => r2 (p.1+c • p.2))).int,le_of_eq ?_⟩
  have hi := (hp.comp (fun p => clockDot p.1 p.1)).int
  have hj := (hp.comp (fun p => clockDot p.2 p.2)).int
  have hk := (hp.comp (fun p => clockDot p.1 p.2)).int
  simp_rw [clock_quadratic]
  have hsum : Integrable (fun w => clockDot (X w) (X w) + c^2 * clockDot (Z w) (Z w))
      (toss d) := hi.add (hj.const_mul (c^2))
  rw [integral_add hsum (hk.const_mul (2*c)),integral_add hi (hj.const_mul (c^2)),
    integral_const_mul,integral_const_mul]
  rfl

/-- Averaging the conditional estimates uses only the trace of the
initial covariance. Both signs will be used to recover equality. -/
theorem clock_square_bound (E : Experiment d) (hv : MomentFlow ν) (he : ν 0 = μ)
    (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    (∫ p, r2 (clockPosition E μ a p + c • clockPosition E μ b p) ∂E.P.prod μ) ≤
        d + c^2*(d:ℝ) + 2*c*((d:ℝ)-clockDeficit μ a b) := by
  have hs : Standard μ := he ▸ hv.normal 0 le_rfl
  have := hs.prob
  have hX := (hv.normal a ha.le).total.preserving (clock_law E hv he ha)
  have hY := (hv.normal b hb.le).total.preserving (clock_law E hv he hb)
  have hi : Integrable (fun p => r2 (clockPosition E μ a p + c • clockPosition E μ b p))
      (E.P.prod μ) := by
    have h₁ := clock_meas E μ a
    have h₂ := clock_meas E μ b
    have h₃ := smooth_r2.continuous.measurable.comp (h₁.add (h₂.const_smul c))
    refine ((hX.integrable.add (hY.integrable.const_mul (c^2))).const_mul 2).mono'
      h₃.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (r2_nonneg _)]
    simpa only [r2_smul,Function.comp_apply,Pi.add_apply] using
      r2_triangle (clockPosition E μ a p) (c • clockPosition E μ b p)
  have hg (u v : ℝ) : Mean μ ((d:ℝ)-clockDeficit μ u v) (fun z => clockGram μ z u v) := by
    have hh := ((Mean.const (μ := μ) (d:ℝ)).add
      ((hs.total.sub (Mean.const (μ := μ) (d:ℝ))).scale (Real.exp (-clockRate u v)))).sub
      (Mean.const (μ := μ) (clockDeficit μ u v))
    exact hh.change_value (by ring)
  have hx := ((hg a a).add ((hg b b).scale (c^2))).add ((hg a b).scale (2*c))
  rw [clockDeficit_self hv.dim hs ha.le,clockDeficit_self hv.dim hs hb.le,sub_zero] at hx
  rw [integral_prod_symm _ hi,← hx.value]
  exact integral_mono hi.integral_prod_right hx.integrable fun z =>
    clock_section_bound E hv.dim μ z ha hb c

#print axioms clock_section_bound
#print axioms clock_square_bound

end
end Landau.Sharp
