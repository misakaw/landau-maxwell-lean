module
public import Sharp.TestProjection
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Pearl
variable {d : ℕ}

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {π : Measure Ω} {ν : Measure Ξ} {Y : Ω → Ξ}
  {V Z U : Ω → ℝ} {f g q : Ξ → ℝ} {a b : ℝ}

def err (π : Measure Ω) (U V : Ω → ℝ) := Real.sqrt (∫ u, (U u - V u)^2 ∂π)

theorem err_norm (hu : MemLp U 2 π) (hv : MemLp V 2 π) :
    err π U V = ‖hu.toLp U - hv.toLp V‖ := by
  have hd : MemLp (fun x => U x-V x) 2 π := hu.sub hv
  have he : hu.toLp U - hv.toLp V = hd.toLp _ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (hu.toLp U) (hv.toLp V),hu.coeFn_toLp,
      hv.coeFn_toLp,hd.coeFn_toLp] with x h₁ h₂ h₃ h₄
    rw [h₁,Pi.sub_apply,h₂,h₃,h₄]
  rw [he,← Real.sqrt_sq (norm_nonneg _),toLp_norm_sq]
  rfl

theorem err_triangle (hu : MemLp U 2 π) (hv : MemLp V 2 π) (hz : MemLp Z 2 π) :
    err π U Z ≤ err π U V + err π V Z := by
  rw [err_norm hu hz,err_norm hu hv,err_norm hv hz]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem err_comm (π : Measure Ω) (U V : Ω → ℝ) : err π U V = err π V U := by
  unfold err
  exact congrArg Real.sqrt (integral_congr_ae (ae_of_all _ fun x => by ring))

theorem err_map (hy : MeasurePreserving Y π ν) (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    err π (f ∘ Y) (g ∘ Y) = err ν f g := by
  have hd : MemLp (fun x => f x-g x) 2 ν := hf.sub hg
  have hm : AEStronglyMeasurable (fun x => (f x-g x)^2) ν :=
    hd.integrable_sq.aestronglyMeasurable
  unfold err
  rw [← hy.map_eq] at hm ⊢
  exact congrArg Real.sqrt (integral_map hy.measurable.aemeasurable hm).symm

theorem err_le (h : (∫ u, (U u-V u)^2 ∂π) ≤ a^2) (ha : 0 ≤ a) :
    err π U V ≤ a :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq ha)

#print axioms err_triangle
#print axioms err_map

end Pearl
end
end Landau.Sharp
