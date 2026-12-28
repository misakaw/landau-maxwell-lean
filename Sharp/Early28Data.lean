module
public import Sharp.Early28Slice
public import Sharp.Residual28Base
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

theorem Narrow.hotVar (h : Narrow ρ k τ) (u : Slice τ σ a) :
    Tendsto (fun n => clockVar (ρ n) (σ n) k/(τ n)^2) atTop (𝓝 (12*a^2)) := by
  have hu := u.time h.time
  have hv := ((Small.var_slope h3).comp hu).mul (u.limit.pow 2)
  have hw := (h.thin.const_mul (order 3)).mul (((Small.gap_slope h3).comp hu).mul u.limit)
  have hz := hv.add hw
  rw [r3,show (2:ℝ)*6*a^2+order 3*0*(4/order 3*a) = 12*a^2 by ring] at hz
  refine hz.congr' ?_
  filter_upwards with n
  rw [Small.var_expand h3]
  simp only [Function.comp_def]
  have ht := h.pos n
  have hs := u.pos n
  field_simp

theorem Narrow.coldVar (h : Narrow ρ k τ) (u : Slice τ σ a) (hi : i ≠ k) :
    Tendsto (fun n => clockVar (ρ n) (σ n) i/τ n) atTop (𝓝 (6*a)) := by
  have hf := Small.temp_zero (f:=fun n => Velocity.diagonal (ρ n) i) h.time (h.faint hi)
  have hh := (Small.cold_variance h3 (u.time h.time) hf).mul u.limit
  rw [r3] at hh
  refine hh.congr' ?_
  filter_upwards with n
  have ht := h.pos n
  have hs := u.pos n
  field_simp

theorem Narrow.coldTemp (h : Narrow ρ k τ) (u : Slice τ σ a) (hi : i ≠ k) :
    Tendsto (fun n => clockTemp (ρ n) (σ n) i/τ n) atTop (𝓝 (6*a)) := by
  have hh := (h.coldVar u hi).add (h.coldMean u hi)
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards with n
  rw [temp_parts,add_div]

theorem Narrow.diffTemp (h : Narrow ρ k τ) (u : Slice τ σ a) (hi : i ≠ k) (hj : j ≠ k) :
    Tendsto (fun n => (clockTemp (ρ n) (σ n) i - clockTemp (ρ n) (σ n) j)/τ n)
      atTop (𝓝 0) := by
  simpa only [sub_self,← sub_div] using (h.coldTemp u hi).sub (h.coldTemp u hj)

theorem Narrow.hotM (h : Narrow ρ k τ) (u : Slice τ σ a) :
    Tendsto (fun n => prescribed (ρ n) (σ n) k/τ n) atTop (𝓝 (6*a)) := by
  obtain ⟨i,j,hi,hj,he⟩ := pair k
  have hh := ((h.coldTemp u hi).add (h.coldTemp u hj)).const_mul (1/order 3)
  rw [show 1/order 3*(6*a+6*a) = 6*a by rw [q3]; ring] at hh
  refine hh.congr' ?_
  filter_upwards with n
  rw [pres_temp h3 (h.standard n),others,triple hi hj he]
  ring

theorem Narrow.coldM (h : Narrow ρ k τ) (u : Slice τ σ a) (hi : i ≠ k) :
    Tendsto (fun n => prescribed (ρ n) (σ n) i) atTop (𝓝 (3/2)) := by
  have hf := Small.temp_zero (f:=fun n => Velocity.diagonal (ρ n) i) h.time (h.faint hi)
  have hh := ((Small.factor_one 3 (u.time h.time)).mul
    (((hf.const_sub ((3:ℕ):ℝ)).div_const (order 3)).sub_const 1)).const_add 1
  rw [show 1+(1:ℝ)*((((3:ℕ):ℝ)-0)/order 3-1) = 3/2 by norm_num [q3] ] at hh
  exact hh

#print axioms Narrow.hotVar
#print axioms Narrow.hotM
#print axioms Narrow.coldM

end Early

end Dual

end
end Landau.Sharp
