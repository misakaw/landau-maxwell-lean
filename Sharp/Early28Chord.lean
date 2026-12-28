module
public import Sharp.Early28Data
public import Sharp.ChordRegime
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Early
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T : ℝ}

variable {ρ : ℕ → Measure (Space 3)} {τ σ : ℕ → ℝ}

open Chord

def info (μ₀ : Measure (Space 3)) (t : ℝ) :=
  chordInfo μ₀ 0 (((3:ℕ):ℝ)/order 3) t

theorem info_hot (μ₀ : Measure (Space 3)) (t : ℝ) (k : Fin 3) :
    info μ₀ t k =
    (upperWidth 3 t-(driftWidth 3 t-angularWidth 3 t)-angularWidth 3 t*diffusivity μ₀ k)/
      (fisherClock 3 t * upperWidth 3 t) := by
  unfold info chordInfo
  rw [band_expansion,zero_mul,add_zero]
  unfold upperWidth meanWidth Chord.offset driftWidth
  ring

theorem info_cold (μ₀ : Measure (Space 3)) (t : ℝ) (i : Fin 3) :
    info μ₀ t i =
    (fisherClock 3 t+(driftWidth 3 t-angularWidth 3 t)/2 +
      angularWidth 3 t*Velocity.diagonal μ₀ i/2) / (fisherClock 3 t * upperWidth 3 t) := by
  unfold info chordInfo upperWidth
  rw [band_expansion,band_expansion]
  unfold meanWidth Chord.offset driftWidth diffusivity
  rw [q3,show ((3:ℕ):ℝ) = 3 by norm_num]
  ring

theorem fisherPos (ht : 0 < t) : 0 < fisherClock 3 t := by
  have hh := bandClock_pos_of_pos h3 (le_refl (0:ℝ)) zero_le_one ht
  rwa [band_expansion,zero_mul,add_zero] at hh

theorem Narrow.fisher (h : Narrow ρ k τ) :
    Tendsto (fun n => fisherClock 3 (τ n) / (τ n)^2) atTop (𝓝 6) := by
  have hh := (fisher_slope h3).comp h.time
  rw [r3] at hh
  exact hh

theorem Narrow.width (h : Narrow ρ k τ) :
    Tendsto (fun n => upperWidth 3 (τ n)/τ n) atTop (𝓝 3) := by
  have hh := (upper_slope h3).comp h.time
  rw [show 2*(((3:ℕ):ℝ)/order 3) = 3 by norm_num [q3] ] at hh
  exact hh

theorem Narrow.separation (h : Narrow ρ k τ) :
    Tendsto (fun n => (driftWidth 3 (τ n)-angularWidth 3 (τ n))/(τ n)^2)
      atTop (𝓝 3) := by
  have hh := (gap_slope h3).comp h.time
  rw [r3,show (6:ℝ)/2 = 3 by norm_num] at hh
  exact hh

theorem Narrow.hotInfo (h : Narrow ρ k τ) :
    Tendsto (fun n => (τ n)^2 * info (ρ n) (τ n) k) atTop (𝓝 (1/6)) := by
  have ha := ((angular_slope h3).comp h.time).mul h.coef
  have hb := (h.width.sub (h.separation.mul (Small.zero_time h.time))).sub ha
  have hh := hb.div (h.fisher.mul h.width) (by norm_num)
  rw [show ((3:ℝ)-3*0-2*0)/(6*3) = 1/6 by norm_num] at hh
  refine hh.congr' ?_
  filter_upwards with n
  have ht := h.pos n
  have h₁ := fisherPos ht
  have h₂ := upper_pos h3 ht
  rw [info_hot,Pi.div_apply]
  simp only [Function.comp_def]
  field_simp

theorem Narrow.coldInfo (h : Narrow ρ k τ) (hi : i ≠ k) :
    Tendsto (fun n => τ n * info (ρ n) (τ n) i) atTop (𝓝 (5/12)) := by
  have ha := (((angular_slope h3).comp h.time).mul (h.faint hi)).div_const 2
  have hb := (h.fisher.add (h.separation.div_const 2)).add ha
  have hh := hb.div (h.fisher.mul h.width) (by norm_num)
  rw [show ((6:ℝ)+3/2+2*0/2)/(6*3) = 5/12 by norm_num] at hh
  refine hh.congr' ?_
  filter_upwards with n
  have ht := h.pos n
  have h₁ := fisherPos ht
  have h₂ := upper_pos h3 ht
  rw [info_cold,Pi.div_apply]
  simp only [Function.comp_def]
  field_simp

#print axioms Narrow.hotInfo
#print axioms Narrow.coldInfo

end Early

end Dual

end
end Landau.Sharp
