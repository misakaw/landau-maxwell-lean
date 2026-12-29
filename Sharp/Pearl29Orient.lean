module
public import Sharp.Pearl29Align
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
variable {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω} {Y : Ω → Space d}
  {V Z : Ω → ℝ}
variable {U : Ω → Space d} {ν : Measure (Space d)} {m : ℕ} {D₀ : ℝ}

theorem dist_of_square (hL : 0 ≤ L) (ha : 0 ≤ a) {x y : ℝ}
    (he : (x-y)^2 ≤ L*a^2) : x-y ≤ Real.sqrt L*a := by
  apply le_of_sq_le_sq _ (by positivity)
  rwa [mul_pow,Real.sq_sqrt hL]

/-- Transferring the unrotated sign only costs the error of predicting
its score from the rotated observation. The leading coefficient is the
square root of the full motion variance, with no factor of two. -/
theorem Compared.upper [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hi : Compared R π Y U p L) (hd : 2 ≤ d) (hc : Lyre.Determinate d)
    (hm : Chime.Moments μ) (ht : Lyre.Light μ)
    (hm' : Chime.Moments ν) (ht' : Lyre.Light ν)
    (hL : 0 ≤ L) (h : Vane.Caps R k 1 L) (ho : Chime.Converges (fun i => (R i).prob) μ)
    (hw : Weak R μ)
    (hy : MeasurePreserving Y π μ) (hu : MeasurePreserving U π ν)
    (hp : MemLp p 2 ν) (hf : FineScore π Y (p ∘ U) k)
    (he : MemLp w 2 μ) (hb : (∫ u, (p (U u)-w (Y u))^2 ∂π) ≤ D₀)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, (R i).cost k ≤ Real.sqrt (L*D₀)+ε := by
  have hP := hp.comp_measurePreserving hu
  obtain ⟨q,hq⟩ := projects hy hP
  have hs := hq.score hm hf
  have hh : err π (p ∘ U) (q ∘ Y) ≤ Real.sqrt D₀ :=
    Real.sqrt_le_sqrt ((hq.best he).trans hb)
  obtain ⟨C,hC,hi⟩ := hi
  let a := ε/(3*Real.sqrt L+C+1)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨n,z,hz,hz',hzs⟩ := simultaneous hd hc hm ht h ho hw hs (sq_pos_of_pos ha)
  obtain ⟨m,f,hf',hf''⟩ := near hc hm' ht' hu hp ha
  have hr := close_three hy hq.mem (Lyre.poly_lp hm hz) hP
    ((Lyre.poly_lp hm' hf').comp_measurePreserving hu) (err_le hz' ha.le) hh hf''
  have hd' : (3*Real.sqrt L+C+1)*a = ε := mul_div_cancel₀ _ (by positivity)
  filter_upwards [hi hz hf' a ha,hzs] with i hi' he'
  rw [Real.sqrt_mul hL]
  linarith only [hd',hi',dist_of_square hL ha.le he',
    mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg L),mul_le_mul_of_nonneg_left hf'' hC]

#print axioms Compared.upper

end Pearl
end
end Landau.Sharp
