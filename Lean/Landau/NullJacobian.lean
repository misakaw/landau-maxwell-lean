module

public import Landau.StrongDerivative

@[expose] public section

/-!
# The integrated Jacobian vanishes on H¹

Two translations in distinct directions commute. Differentiating a
translated pairing in separate parameters leaves exactly one weak
derivative on each factor and never requires a second derivative.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology Dynamics
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {u w : Space d → ℝ} {G H : VectorField d}
  {g v : VelocityL2 d} (i j : Fin d)

theorem translate_cross (u w : VelocityL2 d) (s t : ℝ) :
    ⟪translateL2 i u t, translateL2 j w s⟫ =
      ⟪translateL2 j u (-s), translateL2 i w (-t)⟫ := by
  have he (a b : Fin d) (r q : ℝ) :
      ⟪translateL2 a u r,translateL2 b w q⟫ =
      ∫ x, ⟪u (x+r • e a), w (x+q • e b)⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [translateL2_ae a (g := u) .rfl r,translateL2_ae b (g := w) .rfl q]
      with x hx hy using congrArg₂ (inner ℝ) hx hy
  rw [he,he,← integral_add_right_eq_self (fun x => ⟪u (x + -s • e j),w (x + -t • e i)⟫)
    (t • e i + s • e j)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [neg_smul,neg_smul,show x+(t • e i + s • e j) + -(s • e j) = x + t • e i by abel,
    show x+(t • e i + s • e j) + -(t • e i) = x + s • e j by abel]

theorem translated_deriv_neg (h : HasDerivAt (translateL2 i g) v 0) :
    HasDerivAt (fun s => translateL2 i g (-s)) (-v) (0:ℝ) := by
  have hg : HasDerivAt (translateL2 i g) v (-(0:ℝ)) := by simpa
  simpa only [neg_one_smul,Function.comp_def] using hg.scomp 0 (hasDerivAt_neg 0)

theorem cross_derivatives {u w ui uj wi wj : VelocityL2 d}
    (hi : HasDerivAt (translateL2 i u) ui 0) (hj : HasDerivAt (translateL2 j u) uj 0)
    (hi' : HasDerivAt (translateL2 i w) wi 0) (hj' : HasDerivAt (translateL2 j w) wj 0) :
    ⟪ui,wj⟫ = ⟪uj,wi⟫ := by
  have h (t : ℝ) : ⟪translateL2 i u t,wj⟫ = ⟪-uj,translateL2 i w (-t)⟫ := by
    have ha := HasDerivAt.inner ℝ (hasDerivAt_const (0:ℝ) (translateL2 i u t)) hj'
    have hb := HasDerivAt.inner ℝ (translated_deriv_neg j hj)
      (hasDerivAt_const (0:ℝ) (translateL2 i w (-t)))
    simp only [translate_cross i j u w,inner_zero_left,add_zero] at ha
    simp only [inner_zero_right,zero_add] at hb
    exact ha.unique hb
  have ha := HasDerivAt.inner ℝ hi (hasDerivAt_const (0:ℝ) wj)
  have hb := HasDerivAt.inner ℝ (hasDerivAt_const (0:ℝ) (-uj)) (translated_deriv_neg i hi')
  simp only [h,inner_zero_right,zero_add] at ha
  simp only [inner_zero_left,add_zero,inner_neg_left,inner_neg_right,neg_neg] at hb
  simp only [inner_neg_left] at ha
  exact ha.unique hb

theorem WeakGradient.null_jacobian (h : WeakGradient u G) (hh : WeakGradient w H)
    (hu : MemLp u 2 volume) (hw : MemLp w 2 volume)
    (hg : ∀ k, MemLp (fun x => G x k) 2 volume)
    (hz : ∀ k, MemLp (fun x => H x k) 2 volume) :
    (∫ x, G x i * H x j) = ∫ x, G x j * H x i := by
  rw [(mean_inner (hg i) (hz j)).value,(mean_inner (hg j) (hz i)).value]
  exact cross_derivatives i j
    (h.strong_derivative i hu.coeFn_toLp (hg i).coeFn_toLp)
    (h.strong_derivative j hu.coeFn_toLp (hg j).coeFn_toLp)
    (hh.strong_derivative i hw.coeFn_toLp (hz i).coeFn_toLp)
    (hh.strong_derivative j hw.coeFn_toLp (hz j).coeFn_toLp)

end
end Landau.Velocity
