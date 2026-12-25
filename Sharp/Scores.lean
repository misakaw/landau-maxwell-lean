module
public import Sharp.Localization
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Ω → Space d} {S : Ω → ℝ} {r s : ℝ}

/-- The channel is a coordinate derivative or an infinitesimal rotation.
The negative log score of the observation can be represented by a random
variable on the larger space. Only Gaussian tests are required here. -/
def WeakScores (P : Measure Ω) (Y : Ω → Space d) (U : Channel d → Ω → ℝ) : Prop :=
  ∀ c, MemLp (U c) 2 P ∧ ∀ n : ℕ, ∀ x : Space d,
    (∫ ω, kernel (regR n) (regS n) x (Y ω) * U c ω ∂P) =
      ∫ ω, X c (kernel (regR n) (regS n) x) (Y ω) ∂P

def scaling (r : ℝ) : Channel d → ℝ
  | .inl _ => r
  | .inr _ => 1

theorem channel_kernel (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (c : Channel d) (x : Space d) (r : ℝ) (hs : 0 < s) :
    Mean μ (-scaling r c * (mix μ r s x * X c (logMix μ r s) x))
      (X c (kernel r s x)) := by
  have he := X_exp c (smooth_logMix μ r hs) x
  simp_rw [exp_logMix μ r hs] at he
  rw [← he]
  rcases c with i|⟨i,j⟩
  · exact ((mean_D_kernel x μ r i hs).scale (-r)).congr fun y => (D_kernel_right i x y r s).symm
  have ha := ((mean_D_kernel x μ r j hs).scale (x i)).sub
    ((mean_D_kernel x μ r i hs).scale (x j))
  exact (ha.scale (-1)).congr fun y => by
    change -1 * rot i j (fun z => kernel r s z y) x = rot i j (kernel r s x) y
    rw [neg_one_mul,rot_kernel]

theorem score_marginal (hy : Measurable Y) (hu : MemLp S 2 P) (r : ℝ) (hs : 0 < s) :
    Mean volume (∫ ω, S ω ^ 2 ∂P) (fun x => ∫ ω, kernel r s x (Y ω) * S ω ^ 2 ∂P) := by
  have hm : Mean P (∫ ω, S ω ^ 2 ∂P) (fun ω => S ω ^ 2) := ⟨hu.integrable_sq,rfl⟩
  have hp : MeasurePreserving (fun p : Ω × Space d => (p.1,p.2-r • Y p.1))
      (P.prod volume) (P.prod volume) :=
    (MeasurePreserving.id P).skew_product (g := fun y x => x-r • Y y)
      (by unfold Function.uncurry; fun_prop)
      (ae_of_all _ fun y => (measurePreserving_sub_right volume (r • Y y)).map_eq)
  have ht := ((hm.product (mean_gauss d hs)).preserving hp).marginal
  rw [mul_one] at ht
  exact ht.congr fun _ => integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

/-- Pointwise projection inequality, obtained by testing a nonnegative square. -/
theorem smooth_square {k : Ω → ℝ} (hu : MemLp S 2 P)
    (hk : Measurable k) (hp : ∀ ω, 0 ≤ k ω)
    {C : ℝ} (hb : ∀ ω, k ω ≤ C) {a : ℝ}
    (he : (∫ ω, k ω * S ω ∂P) = -(∫ ω, k ω ∂P) * a) :
    (∫ ω, k ω ∂P)*a^2 ≤ ∫ ω, k ω * S ω^2 ∂P := by
  have hi : Integrable k P := (integrable_const C).mono' hk.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (hp ω)]; exact hb ω)
  have hc : ∀ᵐ ω ∂P, ‖k ω‖ ≤ C :=
    ae_of_all _ fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (hp ω)]; exact hb ω
  have h₂ := hu.integrable_sq.bdd_mul hk.aestronglyMeasurable hc
  have h₁ := (hu.integrable (by norm_num)).bdd_mul hk.aestronglyMeasurable hc
  have h : 0 ≤ ∫ ω, k ω * S ω^2 + k ω*S ω*(2*a) + k ω*a^2 ∂P := by
    refine integral_nonneg fun ω => ?_
    change 0 ≤ k ω*S ω^2 + k ω*S ω*(2*a) + k ω*a^2
    linarith only [mul_nonneg (hp ω) (sq_nonneg (S ω + a))]
  have h₃ : Integrable (fun ω => k ω * S ω^2 + k ω*S ω*(2*a)) P :=
    h₂.add (h₁.mul_const _)
  rw [integral_add h₃ (hi.mul_const _),
    integral_add h₂ (h₁.mul_const _),integral_mul_const,integral_mul_const,he] at h
  linarith only [h]

#print axioms smooth_square
#print axioms channel_kernel
#print axioms score_marginal
end
end Landau.Sharp
