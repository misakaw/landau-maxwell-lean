module

public import Landau.Flux
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Weighted integration, with the weight exp u

All probability statements use the actual measure with density exp u.
The auxiliary Mean predicate records both integrability and the value of
an integral. This keeps zero values of nonintegrable Bochner integrals
from playing any role in the algebra.
-/

namespace Landau.Velocity
open Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ} {u f g : Space d → ℝ}

def law (u : Space d → ℝ) : Measure (Space d) :=
  volume.withDensity fun x => ENNReal.ofReal (Real.exp (u x))

theorem law_integrable (hu : ContDiff ℝ ∞ u) :
    Integrable f (law u) ↔ Integrable (fun x => Real.exp (u x) * f x) := by
  unfold law
  rw [integrable_withDensity_iff_integrable_smul'
    hu.continuous.rexp.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]

theorem law_integral (hu : ContDiff ℝ ∞ u) (f : Space d → ℝ) :
    (∫ x, f x ∂law u) = ∫ x, Real.exp (u x) * f x := by
  unfold law
  rw [integral_withDensity_eq_integral_toReal_smul
    hu.continuous.rexp.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]

def Cancel (u f : Space d → ℝ) := Vanishes (fun x => Real.exp (u x) * f x)

theorem Cancel.add (hf : Cancel u f) (hg : Cancel u g) :
    Cancel u (fun x => f x+g x) :=
  (Vanishes.add hf hg).congr fun x => by dsimp only; ring

theorem Cancel.sub (hf : Cancel u f) (hg : Cancel u g) :
    Cancel u (fun x => f x-g x) :=
  (Vanishes.sub hf hg).congr fun x => by dsimp only; ring

theorem Cancel.const_mul (a : ℝ) (hf : Cancel u f) : Cancel u (fun x => a*f x) :=
  (Vanishes.const_mul a hf).congr fun x => by dsimp only; ring

theorem Cancel.sum {ι : Type*} {s : Finset ι} {F : ι → Space d → ℝ}
    (hf : ∀ i ∈ s, Cancel u (F i)) : Cancel u (fun x => ∑ i ∈ s, F i x) :=
  (Vanishes.sum (F := fun i x => Real.exp (u x)*F i x) hf).congr fun x => by
    simp only [Finset.mul_sum]

theorem Cancel.congr (hf : Cancel u f) (h : ∀ x, f x = g x) : Cancel u g :=
  (funext h : f = g) ▸ hf

theorem Cancel.integral (hf : Cancel u f) (hu : ContDiff ℝ ∞ u) (hi : Integrable f (law u)) :
    (∫ x, f x ∂law u) = 0 :=
  (law_integral hu f).trans (Vanishes.integral_zero hf ((law_integrable hu).mp hi))

theorem cartesian (i : Fin d) (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (hi : Integrable f (law u)) :
    Cancel u (fun x => D i f x + D i u x * f x) := by
  have he : ContDiff ℝ ∞ (fun x => Real.exp (u x)) := by fun_prop
  apply (vanish_D i (he.mul hf) ((law_integrable hu).mp hi)).congr
  intro x
  rw [D_mul i x he hf,D_exp i x hu]
  ring

theorem rotation (i j : Fin d) (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f) :
    Cancel u (fun x => rot i j f x + rot i j u x * f x) := by
  have he : ContDiff ℝ ∞ (fun x => Real.exp (u x)) := by fun_prop
  apply (vanish_rot i j (he.mul hf)).congr
  intro x
  rw [rot_mul i j x he hf,rot_exp i j x hu]
  ring

section Averages
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {v w : Ω → ℝ} {a b : ℝ}

structure Mean (μ : Measure Ω) (a : ℝ) (v : Ω → ℝ) : Prop where
  integrable : Integrable v μ
  value : (∫ x, v x ∂μ) = a

theorem Mean.const [IsProbabilityMeasure μ] (c : ℝ) : Mean μ c (fun _ => c) :=
  ⟨integrable_const _, by simp⟩

theorem Mean.add (h : Mean μ a v) (k : Mean μ b w) :
    Mean μ (a+b) (fun x => v x + w x) :=
  ⟨h.integrable.add k.integrable,
    by rw [integral_add h.integrable k.integrable,h.value,k.value]⟩

theorem Mean.sub (h : Mean μ a v) (k : Mean μ b w) :
    Mean μ (a-b) (fun x => v x - w x) :=
  ⟨h.integrable.sub k.integrable,
    by rw [integral_sub h.integrable k.integrable,h.value,k.value]⟩

theorem Mean.scale (c : ℝ) (h : Mean μ a v) : Mean μ (c*a) (fun x => c*v x) :=
  ⟨h.integrable.const_mul _,by rw [integral_const_mul,h.value]⟩

theorem Mean.div (c : ℝ) (h : Mean μ a v) : Mean μ (a/c) (fun x => v x / c) :=
  ⟨h.integrable.div_const _,by rw [integral_div,h.value]⟩

theorem Mean.eq (h : Mean μ a v) (k : Mean μ b w) (hvw : ∀ x, v x = w x) :
    a = b := h.value.symm.trans ((integral_congr_ae (ae_of_all _ hvw)).trans k.value)

theorem mean_inner (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
    Mean μ ⟪hv.toLp v,hw.toLp w⟫ (fun x => v x * w x) := by
  refine ⟨hv.integrable_mul hw, ?_⟩
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hv.coeFn_toLp,hw.coeFn_toLp] with x hx hy
  rw [hx,hy,Real.inner_apply]

theorem sq_mem_pair (hv : MemLp (fun x => v x ^ 2) 2 μ)
    (hw : MemLp (fun x => w x ^ 2) 2 μ)
    (hm : AEStronglyMeasurable (fun x => v x*w x) μ) :
    MemLp (fun x => v x*w x) 2 μ := by
  apply (hv.add hw).mono hm
  refine ae_of_all _ fun x => ?_
  simp only [Pi.add_apply,Real.norm_eq_abs]
  rw [abs_of_nonneg (add_nonneg (sq_nonneg (v x)) (sq_nonneg (w x)))]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (v x+w x)],by nlinarith [sq_nonneg (v x-w x)]⟩

/-- Fatou's lemma with a uniform integral bound for nonnegative approximants. -/
theorem integrable_fatou {G : ℕ → Ω → ℝ} {C : ℝ}
    (hg : ∀ n, Integrable (G n) μ) (hn : ∀ n x, 0 ≤ G n x)
    (hb : ∀ n, (∫ x, G n x ∂μ) ≤ C)
    (ht : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (v x)))
    (hv : AEStronglyMeasurable v μ) : Integrable v μ := by
  refine ⟨hv, ?_⟩
  have he (x : Ω) : ‖v x‖ₑ = liminf (fun n => ‖G n x‖ₑ) atTop :=
    ((ht x).eNorm.liminf_eq).symm
  change (∫⁻ x, ‖v x‖ₑ ∂μ) < ⊤
  simp_rw [he]
  have h₁ : (∫⁻ x, liminf (fun n => ‖G n x‖ₑ) atTop ∂μ) ≤
      liminf (fun n => ∫⁻ x, ‖G n x‖ₑ ∂μ) atTop :=
    lintegral_liminf_le' (f := fun n x => ‖G n x‖ₑ)
      (fun n => (hg n).aestronglyMeasurable.aemeasurable.eNorm)
  have h₂ : liminf (fun n => ∫⁻ x, ‖G n x‖ₑ ∂μ) atTop ≤ ENNReal.ofReal C := by
    refine liminf_le_of_frequently_le ?_
    refine (Eventually.of_forall fun n => ?_).frequently
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hg n)]
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn n _)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  exact lt_of_le_of_lt (h₁.trans h₂) ENNReal.ofReal_lt_top

end Averages

theorem Mean.cancelled {a : ℝ} (h : Mean (law u) a f) (hu : ContDiff ℝ ∞ u)
    (hg : Cancel u g) (he : ∀ x, g x = f x) : a = 0 :=
  h.value.symm.trans ((hg.congr he).integral hu h.integrable)

end
end Landau.Velocity
