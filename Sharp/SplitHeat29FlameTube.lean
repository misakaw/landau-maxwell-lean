module
public import Sharp.SplitHeat29FlameFloor
public import Sharp.SplitHeat29FlameScalar
public import Sharp.SplitHeat29FlameVariance
public import Sharp.SplitHeat29FlameCloud
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Flame
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreFlame
open Band (mix Flat mix_sq mix_le wall wall_input elapsed ratio high major
  profile weightsAt scheme valid positive_weight match_weight vertex cold_info
  principal H0 H0_deriv width portion portion_eq tangent_sq)
open Rectangle
variable [NeZero d] {ι : Type*} [Fintype ι] {B : Cloud ι d}
    {p : Tray} {a g T δ : ℝ} {k : Fin d}

theorem Feed.payment_cap (v : Feed d δ T T p g a) (hv : MomentFlow ν) (he : ν 0 = B.start)
    (hk : diffusivity B.start k = δ) (hw : 8*p.w ≤ p.y^2) :
    Hot.payment B k T ≤ p.lim := by
  have ht := v.time.1
  have hm : Standard B.start := he ▸ hv.normal 0 le_rfl
  have hy : scale T ≤ 1/10 := by rw [v.last]; exact v.good.hy.2
  have hi := scaled_info v.dim hv he ht hy k
  rw [v.last,v.rank] at hi
  have hx := v.time_cap
  rw [v.full] at hx
  refine charge_limit v.good.y0 v.good.hy.2 v.good.n0 v.good.hw.1 hw hi
    (v.cap hk hw) hx (extract v.good.y0 v.good.n0 ?_)
  intro r l
  obtain ⟨W,hW⟩ := Hot.laws hv.dim hm ht k
  have hu := Hot.aggregate hW hv.dim hv he ht r l
  rw [v.final_unit,hk,v.width] at hu
  unfold Tray.U Tray.D Tray.A at hu
  linarith only [hu]

omit [NeZero d] in
theorem tube_width (hd : 4 ≤ d) (ht : 0 < T) (hy : scale T ≤ 1/10)
    (hδ : 8*(order d*δ) ≤ (d:ℝ)*scale T^3) :
    δ ≤ (1+beta d)*scale T/8 ∧ 8*Band.width d T δ ≤ scale T^2 := by
  have hq := order_pos (d:=d) (by omega)
  have he : order d*(1+beta d) = (d:ℝ) := by
    unfold beta
    field_simp
    unfold order
    ring
  have hj := (Rectangle.small hd).1
  have hx := positive ht
  have h : 8*δ ≤ (1+beta d)*scale T^3 := by
    apply (mul_le_mul_iff_right₀ hq).mp
    rw [← he] at hδ
    linarith only [hδ]
  constructor
  · have h₁ : scale T^2 ≤ 1 :=
      pow_le_one₀ hx.le (by linarith only [hy])
    linarith only [h,mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ (1+beta d)*scale T by positivity)]
  rw [Band.width,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [h]

/-- Explicit positive-time bound for a tube around the hottest axis. -/
theorem cloud_bound (hd : 4 ≤ d) (hv : MomentFlow ν) (he : ν 0 = B.start)
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k)
    (ht : 0 < T) (hy : scale T ≤ 1/10)
    (hw : 8*(order d*diffusivity B.start k) ≤ (d:ℝ)*scale T^3) :
    ScaledD ν T ≤ (d:ℝ)+1 := by
  have hs : Standard B.start := he ▸ hv.normal 0 le_rfl
  obtain ⟨hb,hw'⟩ := tube_width hd ht hy hw
  have hm := Chord.hottest_min hv.dim hs hk
  obtain ⟨p,g,a,v⟩ := feed hd (t:=T) ⟨ht,le_rfl⟩ hy ⟨hm.1,hb⟩
  rw [v.index,v.last] at hw'
  have h := v.payment_cap hv he (k:=k) rfl hw'
  refine (excess hd hv he hk ht hy hb).trans (add_le_of_nonpos_right (sub_nonpos.mpr ?_))
  rw [allowance,v.index,v.last]
  exact h

#print axioms Feed.payment_cap
#print axioms cloud_bound

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
