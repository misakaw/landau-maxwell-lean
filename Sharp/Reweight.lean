module
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
namespace Landau.Sharp

open MeasureTheory Set Filter
open scoped Topology

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {α E : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem integrable_weighted {μ : Measure α} {F : α → E} (hF : Integrable F μ)
    {w : α → ℝ} (hw : Measurable w) {C : ℝ}
    (hbound : ∀ x, |w x| ≤ C) : Integrable (fun x => w x • F x) μ := by
  have hm : AEStronglyMeasurable (fun x => w x • F x) μ :=
    hw.aestronglyMeasurable.smul hF.1
  apply hF.norm.const_mul C |>.mono' hm
  filter_upwards with x
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)

/-- The linear space of moments attainable by bounded measurable weights with
support contained in one member of an increasing exhaustion. -/
private def momentSpace {μ : Measure α} {F : α → E} (hF : Integrable F μ)
    {A : ℕ → Set α}
    (hmono : ∀ i j, i ≤ j → A i ⊆ A j) : Submodule ℝ E where
  carrier := {y | ∃ w : α → ℝ, Measurable w ∧
    ∃ C : ℝ, (∀ x, |w x| ≤ C) ∧
    ∃ k : ℕ, (∀ x, x ∉ A k → w x = 0) ∧
      (∫ x, w x • F x ∂μ) = y}
  zero_mem' := by
    refine ⟨fun _ => 0, measurable_const, 0, ?_, 0, ?_, ?_⟩
    · intro x; simp
    · intro x hx; rfl
    · simp
  add_mem' := by
    intro x y hx hy
    rcases hx with ⟨w, hw, C, hC, k, hk, hxval⟩
    rcases hy with ⟨v, hv, D, hD, l, hl, hyval⟩
    refine ⟨fun z => w z + v z, hw.add hv, C+D, ?_, max k l, ?_, ?_⟩
    · intro z
      calc |w z + v z| ≤ |w z| + |v z| := abs_add_le _ _
           _ ≤ C + D := add_le_add (hC z) (hD z)
    · intro z hz
      have hzk : z ∉ A k := fun h => hz (hmono k (max k l) (le_max_left _ _) h)
      have hzl : z ∉ A l := fun h => hz (hmono l (max k l) (le_max_right _ _) h)
      simp [hk z hzk, hl z hzl]
    · have hwI := integrable_weighted hF hw (C := C) hC
      have hvI := integrable_weighted hF hv (C := D) hD
      rw [show (fun z => (w z+v z) • F z) =
          (fun z => w z • F z + v z • F z) by ext z; simp [add_smul],
        integral_add hwI hvI, hxval, hyval]
  smul_mem' := by
    intro a x hx
    rcases hx with ⟨w, hw, C, hC, k, hk, hxval⟩
    refine ⟨fun z => a*w z, hw.const_mul a, (abs a)*C, ?_, k, ?_, ?_⟩
    · intro z
      calc abs (a*w z) = abs a * abs (w z) := abs_mul _ _
           _ ≤ abs a*C := mul_le_mul_of_nonneg_left (hC z) (abs_nonneg _)
    · intro z hz
      change a*w z = 0
      rw [hk z hz, mul_zero]
    · have hwI := integrable_weighted hF hw (C := C) hC
      rw [show (fun z => (a*w z) • F z) = (fun z => a • (w z • F z)) by
        ext z; simp [mul_smul]]
      rw [integral_smul, hxval]

theorem exists_compactly_supported_reweights {μ : Measure α} {F : α → E} (hF : Integrable F μ)
    [FiniteDimensional ℝ E]
    {A : ℕ → Set α} (hA : ∀ k, MeasurableSet (A k))
    (hmono : ∀ i j, i ≤ j → A i ⊆ A j) (hcover : ∀ x, ∃ k, x ∈ A k) :
    ∃ w : ℕ → α → ℝ,
      (∀ n, Measurable (w n)) ∧
      (∀ n x, w n x ∈ Icc (0:ℝ) 2) ∧
      (∀ n, ∃ k, ∀ x ∉ A k, w n x = 0) ∧
      (∀ n, (∫ x, w n x • F x ∂μ) = ∫ x, F x ∂μ) ∧
      (∀ x, Tendsto (fun n => w n x) atTop (𝓝 1)) := by
  classical
  let W := momentSpace hF hmono
  let G : ℕ → α → E := fun n => (A n).indicator F
  have hGmeas : ∀ n, AEStronglyMeasurable (G n) μ := by
    intro n
    exact hF.1.indicator (hA n)
  have hbound : ∀ n, ∀ᵐ x ∂μ, ‖G n x‖ ≤ ‖F x‖ := by
    intro n
    filter_upwards with x
    by_cases hx : x ∈ A n <;> simp [G, hx]
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (F x)) := by
    filter_upwards with x
    rcases hcover x with ⟨k, hxk⟩
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => F x) atTop (𝓝 (F x))).congr'
    filter_upwards [eventually_atTop.2 ⟨k, fun n hkn => hmono k n hkn hxk⟩] with n hn
    simp [G, hn]
  have hGint : Tendsto (fun n => ∫ x, G n x ∂μ) atTop (𝓝 (∫ x, F x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x => ‖F x‖) hGmeas hF.norm hbound hlim
  have hclosed : IsClosed (W : Set E) := Submodule.isClosed_of_finiteDimensional W
  have hmem : ∀ n, (∫ x, G n x ∂μ) ∈ W := by
    intro n
    let w : α → ℝ := (A n).indicator (fun _ => 1)
    have hw : Measurable w := measurable_const.indicator (hA n)
    refine ⟨w, hw, 1, ?_, n, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ A n <;> simp [w, hx]
    · intro x hx
      simp [w, hx]
    · have heq : (fun x => w x • F x) = G n := by
        funext x
        by_cases hx : x ∈ A n <;> simp [w, G, hx]
      rw [heq]
  have htarget : (∫ x, F x ∂μ) ∈ W := hclosed.mem_of_tendsto hGint (eventually_atTop.2 ⟨0, fun n _ => hmem n⟩)
  let R (n : ℕ) : W := ⟨(∫ x, F x ∂μ) - (∫ x, G n x ∂μ),W.sub_mem htarget (hmem n)⟩
  have hR : Tendsto R atTop (𝓝 0) := by
    rw [tendsto_subtype_rng]
    simpa only [sub_self] using! hGint.const_sub (∫ x, F x ∂μ)
  let I := Fin (Module.finrank ℝ W)
  let b := Module.finBasis ℝ W
  have hw (i : I) : ∃ w : α → ℝ, Measurable w ∧
      ∃ C : ℝ, (∀ x, |w x| ≤ C) ∧ ∃ k : ℕ, (∀ x, x ∉ A k → w x = 0) ∧
      (∫ x, w x • F x ∂μ) = (b i : E) := (b i).property
  choose w hm C hb k hk he using hw
  let c (i : I) (n : ℕ) := b.coord i (R n)
  have hc (i : I) : Tendsto (c i) atTop (𝓝 0) := by
    simpa only [map_zero] using! ((b.coord i).continuous_of_finiteDimensional.tendsto 0).comp hR
  let f (n : ℕ) (x : α) := ∑ i : I, c i n * w i x
  have hf (n) : Measurable (f n) :=
    Finset.measurable_sum _ fun i _ => (hm i).const_mul (c i n)
  have hfl (x) : Tendsto (fun n => f n x) atTop (𝓝 0) := by
    simpa only [zero_mul,Finset.sum_const_zero] using!
      (tendsto_finsetSum Finset.univ fun i _ => (hc i).mul_const (w i x))
  have hbl : Tendsto (fun n => ∑ i : I, |c i n| * C i) atTop (𝓝 0) := by
    simpa only [abs_zero,zero_mul,Finset.sum_const_zero] using!
      (tendsto_finsetSum Finset.univ fun i _ => (hc i).abs.mul_const (C i))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hbl.eventually (gt_mem_nhds zero_lt_one))
  let L := max N (Finset.univ.sup k)
  have ha (n) (hn : L ≤ n) (x) : |f n x| ≤ 1 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine le_trans ?_ (hN n ((le_max_left _ _).trans hn)).le
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb i x) (abs_nonneg _)
  have hz (n) (hn : L ≤ n) (x) (hx : x ∉ A n) : f n x = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hkn : k i ≤ n := (Finset.le_sup hi).trans ((le_max_right _ _).trans hn)
    rw [hk i x (fun h => hx (hmono _ _ hkn h)),mul_zero]
  have heq (n) : (∫ x, f n x • F x ∂μ) = (R n : E) := by
    have hf' (x) : f n x • F x = ∑ i : I, c i n • (w i x • F x) := by
      simp only [f,Finset.sum_smul,mul_smul]
    simp_rw [hf']
    rw [integral_finsetSum _ (f := fun i x => c i n • w i x • F x) (fun i _ =>
      (integrable_weighted hF (hm i) (hb i)).smul (c i n))]
    have hr := congrArg (fun v : W => (v : E)) (b.sum_repr (R n))
    simp only [Submodule.coe_sum,Submodule.coe_smul] at hr
    simp only [integral_smul,he,c,Module.Basis.coord_apply]
    exact hr
  let g (n : ℕ) := (A n).indicator (fun _ => (1:ℝ))
  have hle (n : ℕ) : L ≤ n+L := Nat.le_add_left _ _
  refine ⟨fun n x => g (n+L) x + f (n+L) x,
    fun n => (measurable_const.indicator (hA _)).add (hf _),?_,?_,?_,?_⟩
  · intro n x
    by_cases hx : x ∈ A (n+L)
    · have h := abs_le.mp (ha _ (hle n) x)
      simp only [g,Set.indicator_of_mem hx]
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    simp [g,hx,hz _ (hle n) x hx]
  · intro n
    exact ⟨n+L,fun x hx => by simp [g,hx,hz _ (hle n) x hx]⟩
  · intro n
    have hfg (x) : (g (n+L) x + f (n+L) x) • F x =
        G (n+L) x + f (n+L) x • F x := by
      by_cases hx : x ∈ A (n+L) <;> simp [g,G,hx,add_smul]
    simp_rw [hfg]
    rw [integral_add (hF.indicator (hA _))
      (integrable_weighted hF (hf _) (ha _ (hle n))),heq]
    exact add_sub_cancel _ _
  · intro x
    have hg : Tendsto (fun n => g n x) atTop (𝓝 1) := by
      obtain ⟨k₀,h₀⟩ := hcover x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop k₀] with n hn
      simp only [g,Set.indicator_of_mem (hmono k₀ n hn h₀)]
    have hl := (hg.add (hfl x)).comp (tendsto_add_atTop_nat L)
    simpa only [add_zero] using! hl

#print axioms exists_compactly_supported_reweights
end
end Landau.Sharp
