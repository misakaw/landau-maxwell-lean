module
public import Sharp.Early28Base
public import Sharp.SmallKinematic28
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

/-- A narrow sequence on the terminal time scale. -/
structure Narrow (ρ : ℕ → Measure (Space 3)) (k : Fin 3) (τ : ℕ → ℝ) : Prop where
  standard : ∀ n, Standard (ρ n)
  pos : ∀ n, 0 < τ n
  time : Tendsto τ atTop (𝓝[>] 0)
  thin : Tendsto (fun n => diffusivity (ρ n) k/τ n) atTop (𝓝 0)

/-- The intermediate time may be arbitrarily close to zero relative
to the terminal time, including the case of a zero limiting ratio. -/
structure Slice (τ σ : ℕ → ℝ) (a : ℝ) : Prop where
  within : ∀ n, σ n ∈ Ioc 0 (τ n)
  limit : Tendsto (fun n => σ n/τ n) atTop (𝓝 a)

variable {ρ : ℕ → Measure (Space 3)} {τ σ : ℕ → ℝ}

theorem h3 : 2 ≤ 3 := by decide

theorem q3 : order 3 = 2 := by norm_num [order]
theorem r3 : relaxationRate 3 = 6 := by norm_num [relaxationRate,q3]

theorem Narrow.last (h : Narrow ρ k τ) : Slice τ τ 1 :=
  ⟨fun n => ⟨h.pos n,le_rfl⟩,tendsto_const_nhds.congr' <|
    Eventually.of_forall fun n => (div_self (h.pos n).ne').symm⟩

theorem Narrow.coef (h : Narrow ρ k τ) :
    Tendsto (fun n => diffusivity (ρ n) k) atTop (𝓝 0) :=
  Small.temp_zero h.time h.thin

theorem Slice.pos (u : Slice τ σ a) (n : ℕ) : 0 < σ n :=
  (u.within n).1

theorem Slice.time (u : Slice τ σ a) (h : Tendsto τ atTop (𝓝[>] 0)) :
    Tendsto σ atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨Small.temp_zero h u.limit,Eventually.of_forall u.pos⟩

theorem Slice.x (u : Slice τ σ a) (h : Tendsto τ atTop (𝓝[>] 0)) :
    Tendsto (fun n => Axial.timeX (σ n)/τ n) atTop (𝓝 a) := by
  have ha : Tendsto (fun s => Axial.timeX s / s) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    apply Chord.first_limit (by simp [Axial.timeX])
    exact (Axial.timeX_deriv 0).congr_deriv (by simp [Axial.timeX,Axial.r])
  have hu := (ha.comp (u.time h)).mul u.limit
  rw [one_mul] at hu
  apply hu.congr'
  filter_upwards with n
  dsimp
  have hp := (u.pos n).ne'
  have ht := ((u.pos n).trans_le (u.within n).2).ne'
  field_simp

theorem Slice.c (u : Slice τ σ a) (h : Tendsto τ atTop (𝓝[>] 0)) :
    Tendsto (fun n => (Axial.r (Axial.timeX (σ n))-1)/τ n) atTop (𝓝 (-a)) := by
  simpa only [Axial.r,sub_right_comm (1:ℝ) _ 1,sub_self,zero_sub,neg_div] using
    (u.x h).neg

theorem Slice.cOne (u : Slice τ σ a) (h : Tendsto τ atTop (𝓝[>] 0)) :
    Tendsto (fun n => Axial.r (Axial.timeX (σ n))) atTop (𝓝 1) := by
  simpa only [Axial.r,sub_zero] using
    (Small.temp_zero (f:=fun n => Axial.timeX (σ n)) h (u.x h)).const_sub 1

theorem Narrow.mean (h : Narrow ρ k τ) (u : Slice τ σ a) :
    Tendsto (fun n => meanSq (ρ n) (σ n) k) atTop (𝓝 3) := by
  have hh := (Small.u_one (u.time h.time)).mul (Small.hot_axis h3 h.time h.thin)
  rw [one_mul,show ((3:ℕ):ℝ) = 3 by norm_num] at hh
  exact hh

theorem Narrow.faint (h : Narrow ρ k τ) (hi : i ≠ k) :
    Tendsto (fun n => Velocity.diagonal (ρ n) i/τ n) atTop (𝓝 0) := by
  have hh := h.thin.const_mul (order 3)
  rw [mul_zero] at hh
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg
    ((h.standard n).diag_nonneg i) (h.pos n).le) ?_ hh
  filter_upwards with n
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (Small.cold_diff h3 (h.standard n) rfl hi) (h.pos n).le

theorem Narrow.coldMean (h : Narrow ρ k τ) (u : Slice τ σ a) (hi : i ≠ k) :
    Tendsto (fun n => meanSq (ρ n) (σ n) i/τ n) atTop (𝓝 0) := by
  have hh := (Small.u_one (u.time h.time)).mul (h.faint hi)
  simpa only [mul_zero,← mul_div_assoc,meanSq] using hh

#print axioms Slice.x
#print axioms Narrow.coldMean

end Early

end Dual

end
end Landau.Sharp
