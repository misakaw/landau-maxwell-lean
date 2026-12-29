module
public import Sharp.Soft29Fatou
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Soft

open MeasureTheory
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {C ε t : ℝ}

def part (t a b : ℝ) := max 0 (|a-b|-t*a^2)

theorem part_bound (ht : 0 < t) (a b : ℝ) : ‖part t a b‖ ≤ 1/t+|b| := by
  unfold part
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left (0:ℝ) _)]
  refine max_le (by positivity) ?_
  have h : |a| ≤ 1/t+t*a^2 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ ht]
    nlinarith [sq_nonneg (t*|a|-1),sq_abs a,
      show (t*|a|)^2 = t^2*a^2 by rw [mul_pow,sq_abs] ]
  linarith [abs_sub a b]

theorem part_limit (ht : 0 < t) (a : ℝ) : part t a a = 0 := by
  simp only [part,sub_self,abs_zero,zero_sub]
  exact max_eq_left (neg_nonpos.mpr (mul_nonneg ht.le (sq_nonneg _)))

variable [IsFiniteMeasure P]

theorem part_integral (ht : 0 < t)
    (hf : ∀ j, Integrable (f j) P) (hg : Integrable g P)
    (hs : ∀ j, Integrable (fun w => f j w^2) P)
    (hlim : ∀ᵐ w ∂P, Tendsto (fun j => f j w) atTop (𝓝 (g w))) :
    Tendsto (fun j => ∫ w, part t (f j w) (g w) ∂P) atTop (𝓝 0) := by
  rw [← integral_zero (μ:=P) (G:=ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun w => 1/t+|g w|) ?_
    ((integrable_const _).add hg.abs) (fun _ => ae_of_all _ fun _ => part_bound ht _ _) ?_
  · exact fun j => ((integrable_const (0:ℝ)).sup
      (((hf j).sub hg).abs.sub ((hs j).const_mul t))).aestronglyMeasurable
  filter_upwards [hlim] with w hw
  have hc : Continuous (fun a => part t a (g w)) := by unfold part; fun_prop
  simpa only [part_limit ht,Function.comp_def] using (hc.tendsto _).comp hw

theorem integral_limit
    (hf : ∀ j, Integrable (f j) P)
    (hs : ∀ j, Integrable (fun w => f j w ^ 2) P)
    (hb : ∀ᶠ j in atTop, (∫ w, f j w ^ 2 ∂P) ≤ C)
    (hlim : ∀ᵐ w ∂P, Tendsto (fun j => f j w) atTop (𝓝 (g w))) :
    Integrable g P ∧ Tendsto (fun j => ∫ w, f j w ∂P) atTop (𝓝 (∫ w, g w ∂P)) := by
  have hm := aestronglyMeasurable_of_tendsto_ae _ (fun j => (hf j).aestronglyMeasurable) hlim
  have hg := ((memLp_two_iff_integrable_sq hm).mpr (square_limit hs hb hlim)).integrable
    (by norm_num)
  refine ⟨hg,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let t := (ε/2)/(|C|+1)
  have ht : 0 < t := by unfold t;positivity
  have hC : t*C ≤ ε/2 := by
    calc
      _ ≤ t*(|C|+1) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self C]) ht.le
      _ = ε/2 := div_mul_cancel₀ _ (by positivity)
  have hp := part_integral ht hf hg hs hlim
  filter_upwards [hb,hp.eventually (gt_mem_nhds (half_pos hε))] with j hj he
  have hi : Integrable (fun w => part t (f j w) (g w)) P :=
    (integrable_const (0:ℝ)).sup (((hf j).sub hg).abs.sub ((hs j).const_mul t))
  rw [dist_eq_norm,← integral_sub (hf j) hg]
  apply lt_of_le_of_lt (norm_integral_le_integral_norm _)
  apply lt_of_le_of_lt (integral_mono ((hf j).sub hg).norm
    (hi.add ((hs j).const_mul t)) (fun w => ?_))
  · simp only [Pi.add_apply]
    rw [integral_add hi ((hs j).const_mul t),integral_const_mul]
    exact add_lt_add_of_lt_of_le he (mul_le_mul_of_nonneg_left hj ht.le |>.trans hC)
      |>.trans_eq (add_halves ε)
  change ‖f j w-g w‖ ≤ part t (f j w) (g w)+t*f j w^2
  rw [Real.norm_eq_abs,← sub_le_iff_le_add]
  exact le_max_right _ _

#print axioms part_integral
#print axioms integral_limit

end Soft
end
end Landau.Sharp
