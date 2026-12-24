module

public import Landau.Regular

@[expose] public section

/-!
# Square roots and unweighted graph norms

The weak identities below allow arbitrary smooth L² test functions whose
derivative under consideration belongs to L². Compact support is not needed.
-/

namespace Landau.Velocity
open MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ} {u f g : Space d → ℝ}
def root (u : Space d → ℝ) (x : Space d) := Real.exp ((1/2)*u x)

theorem root_sq (u : Space d → ℝ) (x : Space d) :
    root u x ^ 2 = Real.exp (u x) := by
  unfold root
  rw [pow_two,← Real.exp_add]
  congr 1
  ring

@[fun_prop] theorem smooth_root (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (root u) := by
  unfold root
  fun_prop

theorem D_root (hu : ContDiff ℝ ∞ u) (i : Fin d) (x : Space d) :
    D i (root u) x = (1/2) * root u x * D i u x := by
  unfold root
  rw [D_exp i x (contDiff_const.mul hu), D_mul i x contDiff_const hu,D_const]
  ring

theorem rot_root (hu : ContDiff ℝ ∞ u) (i j : Fin d) (x : Space d) :
    rot i j (root u) x = (1/2) * root u x * rot i j u x := by
  unfold rot
  rw [D_root hu,D_root hu]
  ring

theorem mem_root [IsProbabilityMeasure (law u)] (hu : ContDiff ℝ ∞ u) :
    MemLp (root u) 2 volume := by
  rw [memLp_two_iff_integrable_sq (smooth_root hu).continuous.aestronglyMeasurable]
  simp only [root_sq]
  simpa only [mul_one] using
    (law_integrable hu).mp (integrable_const (μ := law u) (1:ℝ))

theorem four_energy (hu : ContDiff ℝ ∞ u) (he : ∀ x, 2*g x = root u x * f x) :
    4 * (∫ x, g x^2) = energy u f := by
  rw [energy_eq, law_integral hu, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hv := congrArg (fun t : ℝ => t^2) (he x)
  simp only [mul_pow,root_sq] at hv
  norm_num at hv
  exact hv

theorem mem_by_root (hu : ContDiff ℝ ∞ u) (hg : Continuous g) (hf : MemLp f 2 (law u))
    (he : ∀ x, 2*g x = root u x * f x) : MemLp g 2 volume := by
  rw [memLp_two_iff_integrable_sq hg.aestronglyMeasurable]
  have hi := (law_integrable hu).mp (mean_energy hf).integrable
  refine (hi.const_mul (1/4)).congr (ae_of_all _ fun x => ?_)
  have hv := congrArg (fun t : ℝ => t^2) (he x)
  simp only [mul_pow,root_sq] at hv
  linarith only [hv]

theorem mem_D_root (h : Regular u) (i : Fin d) :
    MemLp (D i (root u)) 2 volume :=
  mem_by_root h.smooth (smooth_D i (smooth_root h.smooth)).continuous (h.score i)
    (fun x => by rw [D_root h.smooth]; ring)

theorem mem_rot_root (h : Regular u) (i j : Fin d) :
    MemLp (rot i j (root u)) 2 volume :=
  mem_by_root h.smooth (smooth_rot i j (smooth_root h.smooth)).continuous (h.spin i j)
    (fun x => by rw [rot_root h.smooth]; ring)

theorem energy_D_root (hu : ContDiff ℝ ∞ u) (i : Fin d) :
    4 * (∫ x, D i (root u) x ^ 2) = info u i :=
  four_energy hu (f := D i u) (g := D i (root u)) fun x => by rw [D_root hu]; ring

theorem energy_rot_root (hu : ContDiff ℝ ∞ u) (i j : Fin d) :
    4 * (∫ x, rot i j (root u) x ^ 2) = energy u (rot i j u) :=
  four_energy hu (f := rot i j u) (g := rot i j (root u)) fun x => by rw [rot_root hu]; ring

theorem toLp_norm_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → ℝ}
    (hf : MemLp F 2 μ) :
    ‖hf.toLp F‖^2 = ∫ x, (F x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,← (mean_inner hf hf).value]
  simp only [pow_two]

theorem norm_D_root (h : Regular u) (i : Fin d) :
    4 * ‖(mem_D_root h i).toLp _‖^2 = info u i := by
  rw [toLp_norm_sq,energy_D_root h.smooth]

theorem norm_rot_root (h : Regular u) (i j : Fin d) :
    4 * ‖(mem_rot_root h i j).toLp _‖^2 = energy u (rot i j u) := by
  rw [toLp_norm_sq,energy_rot_root h.smooth]

theorem weak_D (i : Fin d) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (mf : MemLp f 2 volume) (mg : MemLp g 2 volume)
    (df : MemLp (D i f) 2 volume) (dg : MemLp (D i g) 2 volume) :
    -⟪mf.toLp _,dg.toLp _⟫ = ⟪df.toLp _,mg.toLp _⟫ := by
  have hm := (mean_inner df mg).add (mean_inner mf dg)
  have hv := (vanish_D i (hf.mul hg) (mf.integrable_mul mg)).congr
    (g := fun x => D i f x * g x + f x * D i g x) fun x => D_mul i x hf hg
  have he := hm.value.symm.trans (hv.integral_zero hm.integrable)
  linarith only [he]

theorem weak_rot (i j : Fin d) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (mf : MemLp f 2 volume) (mg : MemLp g 2 volume)
    (df : MemLp (rot i j f) 2 volume) (dg : MemLp (rot i j g) 2 volume) :
    -⟪mf.toLp _,dg.toLp _⟫ = ⟪df.toLp _,mg.toLp _⟫ := by
  have hm := (mean_inner df mg).add (mean_inner mf dg)
  have hv := (vanish_rot i j (hf.mul hg)).congr
    (g := fun x => rot i j f x * g x + f x * rot i j g x) fun x => rot_mul i j x hf hg
  have he := hm.value.symm.trans (hv.integral_zero hm.integrable)
  linarith only [he]

end
end Landau.Velocity
