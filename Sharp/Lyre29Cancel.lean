module
public import Sharp.Lyre29Tilt
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Lyre
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Velocity.Atom Landau.Angular
open Chime (Moments Converges)
open scoped RealInnerProductSpace
variable {μ ν : Measure (Space d)} {f g p q w : Space d → ℝ} {n : ℕ} {a s : ℝ}
variable [IsProbabilityMeasure μ] {U : Lp ℝ 2 μ}

theorem zero_pair (hc : Determinate d) (hm : Moments μ) (ht : Light μ)
    (hw : UnitWeight μ w s) (hv : UnitWeight μ (fun x => w x+U x) s)
    (hs : 0 < s)
    (hu : ∀ ⦃n f⦄, Poly (d:=d) n f → (∫ x, U x*f x ∂μ) = 0)
    (hf : MemLp f 2 μ) : (∫ x, U x*f x ∂μ) = 0 := by
  have he : tilt μ (fun x => w x+U x) s = tilt μ w s := by
    apply hc _ _ hv.prob hw.prob (hv.moments hm) (hw.moments hm) (hv.light ht) (hw.light ht)
    intro n p hp
    have ha := poly_lp hm hp
    rw [hv.value,hw.value]
    simp only [add_mul]
    rw [integral_add (show Integrable (fun x => w x*p x) μ from hw.sq.integrable_mul ha)
      (show Integrable (fun x => U x*p x) μ from (Lp.memLp U).integrable_mul ha),hu hp,add_zero]
  have hh := congrArg (fun ν => ∫ x, f x ∂ν) he
  change (∫ x, f x ∂(tilt μ (fun x => w x+U x) s)) = _ at hh
  rw [hv.value,hw.value] at hh
  have ha := mul_left_cancel₀ hs.ne' hh
  simp only [add_mul] at ha
  rw [integral_add (show Integrable (fun x => w x*f x) μ from hw.sq.integrable_mul hf)
    (show Integrable (fun x => U x*f x) μ from (Lp.memLp U).integrable_mul hf),add_eq_left] at ha
  exact ha

theorem annihilate (hc : Determinate d) (hm : Moments μ) (ht : Light μ)
    (hu : ∀ ⦃n f⦄, Poly (d:=d) n f → (∫ x, U x*f x ∂μ) = 0)
    (hf : MemLp f 2 μ) : (∫ x, U x*f x ∂μ) = 0 := by
  let w := fun x => 1+|U x|
  have hp := Lp.memLp U
  have hq : MemLp w 2 μ := (memLp_const 1).add hp.abs
  have hv : Measurable (fun x => U x) := (Lp.stronglyMeasurable U).measurable
  have hw : Measurable w := measurable_const.add (continuous_abs.measurable.comp hv)
  have ha : 0 < ∫ x, w x ∂μ := by
    have hb := integral_mono (integrable_const (μ:=μ) (1:ℝ)) (hq.integrable (by norm_num))
      (fun x => show 1 ≤ w x from le_add_of_nonneg_right (abs_nonneg _))
    exact zero_lt_one.trans_le (show 1 ≤ ∫ x, w x ∂μ by simpa using hb)
  let s := (∫ x, w x ∂μ)⁻¹
  have hs : 0 < s := inv_pos.mpr ha
  have hg : UnitWeight μ w s :=
    ⟨hw,fun _ => add_nonneg zero_le_one (abs_nonneg _),hq,hs.le,inv_mul_cancel₀ ha.ne'⟩
  refine zero_pair hc hm ht hg ⟨hw.add hv,?_,hq.add hp,hs.le,?_⟩ hs hu hf
  · intro x
    have hl := neg_le_abs (U x)
    dsimp [w]
    linarith only [hl]
  have hz : (∫ x, U x ∂μ) = 0 := by simpa using hu (Poly.const 0 1)
  rw [integral_add (hq.integrable (by norm_num)) (hp.integrable (by norm_num)),hz,add_zero]
  exact hg.norm

#print axioms annihilate

end Lyre
end
end Landau.Sharp
