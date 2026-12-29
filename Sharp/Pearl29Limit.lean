module
public import Sharp.Pearl29Bridge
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

open Landau.Velocity.LocalLimit Landau.Velocity.Atom Landau.Angular Landau.Sharp.Dual
open Glide
variable {k : Fin d} {n : ℕ} {g f z p q w : Space d → ℝ}
  {F P : ℕ → Space d → ℝ} {R : ℕ → Packet d} {μ : Measure (Space d)}
  {a b t u c r s L M K B : ℝ}

def Signed (R : ℕ → Packet d) (μ : Measure (Space d)) (q : Space d → ℝ)
    (A : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ ⦃n z⦄, Poly (d:=d) n z → ∃ t : ℝ,
    Tendsto (fun i => (R i).signed z) atTop (𝓝 t) ∧
    (t-A)^2 ≤ B*(∫ x, (q x-z x)^2 ∂μ)

theorem Signed.limit [IsProbabilityMeasure μ] {A : ℝ} (hi : Signed R μ q A)
    (hd : 2 ≤ d) (hc : Lyre.Determinate d)
    (hm : Chime.Moments μ) (ht : Lyre.Light μ)
    (h : Vane.Caps R k 1 L) (ho : Chime.Converges (fun i => (R i).prob) μ)
    (hw : Weak R μ) (hs : Score μ k q) :
    Tendsto (fun i => (R i).cost k) atTop (𝓝 A) := by
  obtain ⟨B,hB,hb⟩ := hi
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let t := ε/4
  have ht' : 0 < t := by unfold t; positivity
  let r := t^2/(B+|L|+1)
  have hr : 0 < r := by unfold r; positivity
  have hl : (B+|L|+1)*r = t^2 := mul_div_cancel₀ _ (by positivity)
  have hl' : L*r ≤ t^2 := by
    rw [← hl]
    exact mul_le_mul_of_nonneg_right (by linarith only [le_abs_self L,hB]) hr.le
  have hb' : B*r ≤ t^2 := by
    rw [← hl]
    exact mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg L]) hr.le
  obtain ⟨n,z,hz,hq,he⟩ := simultaneous hd hc hm ht h ho hw hs hr
  obtain ⟨u,hu,hv⟩ := hb hz
  have ha : |u-A| ≤ t := by
    apply le_of_sq_le_sq _ ht'.le
    rw [sq_abs]
    exact hv.trans ((mul_le_mul_of_nonneg_left hq hB).trans hb')
  filter_upwards [he,(Metric.tendsto_nhds.mp hu) t ht'] with i hi hd'
  have ha' : |(R i).cost k-(R i).signed z| ≤ t := by
    apply le_of_sq_le_sq _ ht'.le
    rw [sq_abs]
    exact hi.trans hl'
  rw [Real.dist_eq] at hd' ⊢
  have hp : ε = 4*t := by unfold t; ring
  linarith only [abs_sub_le ((R i).cost k) ((R i).signed z) A,
    abs_sub_le ((R i).signed z) u A,ha,ha',hd',hp,ht']

#print axioms Signed.limit

end Pearl
end
end Landau.Sharp
