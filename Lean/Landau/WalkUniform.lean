module

public import Landau.LinearLaw

@[expose] public section

/-! Uniform finite choices and the resulting Markov transition on an arbitrary state space. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000


variable {ι X Y : Type*} [Fintype ι] [Nonempty ι]

def uniform (f : ι → ℝ) : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ i, f i

theorem card_pos (ι : Type*) [Fintype ι] [Nonempty ι] : 0 < (Fintype.card ι : ℝ) :=
  by exact_mod_cast Fintype.card_pos

theorem uniform_const (ι : Type*) [Fintype ι] [Nonempty ι] (c : ℝ) :
    uniform (fun _ : ι => c) = c := by
  simp only [uniform,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (card_pos ι).ne' c

omit [Nonempty ι] in
theorem uniform_mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : uniform f ≤ uniform g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)

theorem uniform_le {f : ι → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) : uniform f ≤ c :=
  (uniform_mono h).trans_eq (uniform_const ι c)

omit [Nonempty ι] in
theorem uniform_add (f g : ι → ℝ) :
    uniform (fun i => f i + g i) = uniform f + uniform g := by
  simp only [uniform,Finset.sum_add_distrib,mul_add]

omit [Nonempty ι] in
theorem uniform_mul (f : ι → ℝ) (c : ℝ) :
    uniform (fun i => c * f i) = c * uniform f := by
  rw [uniform,uniform,← Finset.mul_sum,mul_left_comm]

theorem uniform_offset (f : ι → ℝ) (c : ℝ) :
    uniform (fun i => f i - c) = uniform f - c := by
  simpa only [sub_eq_add_neg,uniform_const] using uniform_add f (fun _ => -c)

omit [Nonempty ι] in
theorem uniform_abs (f : ι → ℝ) : |uniform f| ≤ uniform (fun i => |f i|) := by
  rw [uniform,uniform,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (Fintype.card ι : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

omit [Nonempty ι] in
theorem uniform_pair (f : (ι × Bool) → ℝ) :
    uniform f = uniform (fun i => (f (i,true) + f (i,false))/2) := by
  rw [uniform,uniform,Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_ofNat]
  simp only [Fintype.sum_bool,← Finset.sum_div]
  ring

variable [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
  {F : ι → X → Y} {g : Y → ℝ}

def push (F : ι → X → Y) (μ : Measure X) : Measure Y :=
  ENNReal.ofReal (Fintype.card ι : ℝ)⁻¹ • Measure.sum (fun i => μ.map (F i))

theorem push_prob [IsProbabilityMeasure μ] (hF : ∀ i, Measurable (F i)) :
    IsProbabilityMeasure (push F μ) := by
  constructor
  rw [push,smul_apply,smul_eq_mul,Measure.sum_apply _ MeasurableSet.univ,
    tsum_fintype]
  have hp (i : ι) : μ.map (F i) univ = 1 := by rw [Measure.map_apply (hF i) MeasurableSet.univ,preimage_univ,measure_univ]
  rw [Finset.sum_congr rfl (fun i _ => hp i)]
  simp_rw [← ENNReal.ofReal_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (f := fun _ : ι => (1:ℝ)) (fun _ _ => zero_le_one)]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ (card_pos ι).ne',ENNReal.ofReal_one]

omit [Nonempty ι] in
theorem push_integrable (hF : ∀ i, Measurable (F i)) (hg : Measurable g)
    (hi : ∀ i, Integrable (fun x => g (F i x)) μ) : Integrable g (push F μ) := by
  unfold push
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  rw [Measure.sum_fintype,integrable_finsetSum_measure]
  exact fun i _ => (integrable_map_measure hg.aestronglyMeasurable (hF i).aemeasurable).mpr (hi i)

omit [Nonempty ι] in
theorem integral_push (hF : ∀ i, Measurable (F i)) (hg : Measurable g)
    (hi : ∀ i, Integrable (fun x => g (F i x)) μ) :
    (∫ y, g y ∂push F μ) = ∫ x, uniform (fun i => g (F i x)) ∂μ := by
  have hm (i : ι) : Integrable g (μ.map (F i)) :=
    (integrable_map_measure hg.aestronglyMeasurable (hF i).aemeasurable).mpr (hi i)
  simp only [push,integral_smul_measure,ENNReal.toReal_ofReal (by positivity :
    0 ≤ (Fintype.card ι : ℝ)⁻¹),smul_eq_mul,Measure.sum_fintype,
    integral_finsetSum_measure (μ := fun i => μ.map (F i)) (fun i _ => hm i),uniform]
  rw [integral_const_mul,integral_finsetSum _ (f := fun i x => g (F i x)) (fun i _ => hi i)]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun i _ =>
    integral_map (hF i).aemeasurable hg.aestronglyMeasurable)

omit [Nonempty ι] in
theorem integrable_uniform {f : ι → X → ℝ} (hi : ∀ i, Integrable (f i) μ) :
    Integrable (fun x => uniform (fun i => f i x)) μ :=
  (integrable_finsetSum Finset.univ fun i _ => hi i).const_mul _

omit [Nonempty ι] in
theorem push_map {Z : Type*} [MeasurableSpace Z] {T : Y → Z}
    (hF : ∀ i, Measurable (F i)) (hT : Measurable T) :
    (push F μ).map T = push (fun i => T ∘ F i) μ := by
  rw [push,Measure.map_smul _ hT.aemeasurable,Measure.map_sum hT.aemeasurable,push]
  refine congrArg (_ • ·) (congrArg Measure.sum ?_)
  exact funext fun i => Measure.map_map hT (hF i)

end
end Landau.Velocity.Walk
