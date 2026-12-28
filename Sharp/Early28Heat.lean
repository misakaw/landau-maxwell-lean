module
public import Sharp.Early28Target
public import Sharp.Early28Data
public import Sharp.Residual28Force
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

def target (μ₀ : Measure (Space 3)) (k : Fin 3) (s : ℝ) (i : Fin 3) :=
  heatTarget μ₀ s (Axial.timeX s) (Axial.r (Axial.timeX s))
    (diffusivity μ₀ k*s) (diffusivity μ₀ k) i

theorem target_cold (hn : Standard μ₀) (hs : 0 < s) (k i : Fin 3) :
    target μ₀ k s i =
      Axial.r (Axial.timeX s)/2 +
      (3*Axial.timeX s*(1-prescribed μ₀ s i) + diffusivity μ₀ k*(1/2+s)) /
        prescribed μ₀ s i := by
  have hp := matrix_pos h3 hn hs i
  rw [target,heatTarget,demand,driftRate,q3,show ((3:ℕ):ℝ) = 3 by norm_num]
  field_simp
  ring

theorem target_hot (hn : Standard μ₀) (hs : 0 < s) (k : Fin 3) :
    target μ₀ k s k =
      Axial.r (Axial.timeX s)/2 - 3*Axial.timeX s + (1/2+5/4*s) +
        error μ₀ k s/prescribed μ₀ s k := by
  have hp := matrix_pos h3 hn hs k
  rw [target_cold hn hs]
  field_simp
  unfold error remainder rest prescribed
  ring

theorem Narrow.error (h : Narrow ρ k τ) (u : Slice τ σ a) :
    Tendsto (fun n => Early.error (ρ n) k (σ n) / prescribed (ρ n) (σ n) k / τ n)
      atTop (𝓝 0) := by
  have ha := (h.scaledError u).abs
  rw [abs_zero] at ha
  refine squeeze_zero_norm' ?_ ha
  filter_upwards [(thermalSlope.comp (u.time h.time)).eventually
    (lt_mem_nhds (by norm_num : (1:ℝ) < 6))] with n hn
  have hp := matrix_pos h3 (h.standard n) (u.pos n) k
  have hM : σ n ≤ prescribed (ρ n) (σ n) k := by
    have hu := (lt_div_iff₀ (u.pos n)).mp
      (show 1 < (1-thermalFactor 3 (σ n))/σ n from hn)
    rw [prescribed]
    linarith only [hu,mul_nonneg (thermalFactor_pos 3 (σ n)).le
      ((h.standard n).diffusivity_nonneg h3 k)]
  rw [Real.norm_eq_abs,div_div]
  simp only [abs_div,abs_mul,abs_of_pos hp,abs_of_pos (h.pos n),abs_of_pos (u.pos n)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos (u.pos n) (h.pos n))
    (mul_le_mul_of_nonneg_right hM (h.pos n).le)

theorem Narrow.hotTarget (h : Narrow ρ k τ) (u : Slice τ σ a) :
    Tendsto (fun n => (target (ρ n) k (σ n) k-1)/τ n)
      atTop (𝓝 (-9/4*a)) := by
  have hh := ((((u.c h.time).div_const 2).sub ((u.x h.time).const_mul 3)).add
    (u.limit.const_mul (5/4:ℝ))).add (h.error u)
  rw [show -a/2-3*a+5/4*a+0 = -9/4*a by ring] at hh
  refine hh.congr' ?_
  filter_upwards with n
  rw [target_hot (h.standard n) (u.pos n)]
  ring

theorem Narrow.coldTarget (h : Narrow ρ k τ) (u : Slice τ σ a) (hi : i ≠ k) :
    Tendsto (fun n => (target (ρ n) k (σ n) i-1/2)/τ n)
      atTop (𝓝 (-3/2*a)) := by
  have hv := (Small.zero_time (u.time h.time)).const_add (1/2:ℝ)
  have hm := h.coldM u hi
  have hw := (((u.x h.time).const_mul 3).mul (hm.const_sub 1)).add (h.thin.mul hv)
  have hh := ((u.c h.time).div_const 2).add (hw.div hm (by norm_num))
  rw [show -a/2+(3*a*(1-3/2)+0*(1/2+0))/(3/2) = -3/2*a by ring] at hh
  refine hh.congr' ?_
  filter_upwards with n
  rw [target_cold (h.standard n) (u.pos n),Pi.div_apply]
  ring

#print axioms Narrow.hotTarget
#print axioms Narrow.coldTarget

end Early

end Dual

end
end Landau.Sharp
