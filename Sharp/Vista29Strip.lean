module
public import Sharp.Vista29Mix
public import Sharp.SplitHeat29FlameCriteria
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Vista
variable {d : ℕ}

open Dual.SplitHeat.Rectangle Dual.SplitHeat.BeamModel Landau.Dynamics Landau.Velocity.Walk
variable {t j a b δ : ℝ}
open Dual.SplitHeat
variable {w P B y v f : ℝ}
open Landau.Velocity.Atom Landau.Angular Landau.Paper Landau.Paper.TwoBeamAudit

/-- The remaining open interval for the scalar comparison. -/
structure Strip (d : ℕ) (t δ w : ℝ) : Prop where
  dim : 4 ≤ d
  time : 0 < t
  width : w = Band.width d t δ
  lo : scale t^2 < 8*w
  hi : 8*w < 1-10*scale t

namespace Strip
variable (h : Strip d t δ w)
include h

theorem pos : 0 < w := by linarith only [sq_nonneg (scale t),h.lo]

theorem short : scale t ≤ 1/10 := by linarith only [h.pos,h.hi]

theorem value : δ = (1+beta d)*scale t*w := by
  have hs := positive h.time
  have hj := (small h.dim).1
  rw [h.width,Band.width,mul_div_cancel₀ _ (by positivity)]

theorem range : δ ∈ Ioc 0 (scale t) := by
  have hs := positive h.time
  have hj := small h.dim
  have hj₀ := hj.1
  have hw := h.pos
  rw [h.value]
  refine ⟨by positivity,?_⟩
  have hl : (1+beta d)*w ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right hj.2 hw.le,h.hi,hs]
  linarith only [mul_le_mul_of_nonneg_right hl hs.le]

theorem vpos : 0 < travelTime t := (travelTime_range h.time h.short).1

theorem fpos : 0 < price d δ t :=
  (price_bound h.dim h.time (Ioc_subset_Icc_self h.range)).1

theorem conclusion (hB : B ≤ lead (beta d) (travelTime t) (scale t)*w)
    (hP : P ≤ price d δ t*scale t*Real.sqrt (5/4*(2*1*mass (beta d) (travelTime t) w)) +
      B + Real.sqrt (spent δ*(2*rateCap (beta d)*mass (beta d) (travelTime t) w))) :
    P ≤ Flame.envelope (scale t) w :=
  collect ⟨(positive h.time).le,h.short⟩ h.pos.le (Ioc_subset_Icc_self (small h.dim))
    (Ioc_subset_Icc_self (travelTime_range h.time h.short))
    (price_bound h.dim h.time (Ioc_subset_Icc_self h.range)).2 h.value hB hP

end Strip

theorem suffices_on_strip [NeZero d] (hd : 4 ≤ d)
    (h : ∀ m : ℕ, m ≤ d+d*(d+1)/2+1 → ∀ C : Cloud (Fin m) d, Standard C.start →
      ∀ k : Fin d, MinDiffusion C.start (diffusivity C.start k) →
        ∀ t w, Strip d t (diffusivity C.start k) w →
          Hot.payment C k t ≤ Flame.envelope (scale t) w) :
    allTimes d = (d:ℝ≥0∞)+1 :=
  Flame.criterion hd fun m hm C hC k hk t ht w hw l u =>
    h m hm C hC k hk t w ⟨hd,ht,hw,l,u⟩

#print axioms Strip.conclusion
#print axioms suffices_on_strip

end Vista
end
end Landau.Sharp
