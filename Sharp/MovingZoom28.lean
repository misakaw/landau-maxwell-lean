module
public import Sharp.MovingGood28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Moving

open Landau.Velocity.Atom

variable {j i k : Fin d} {v w : Space d}


variable {θ : ℝ} {τ : ℕ → ℝ} {V : ℕ → Space d} {ρ : ℕ → Measure (Space d)} {c : ℝ}

def zoom (j : Fin d) (θ : ℝ) (v : Space d) : Space d :=
  fun i => if i = j then v i else v i/Real.sqrt θ

theorem label_mul (j : Fin d) (hθ : 0 < θ) (t : ℝ) (z : Space d) :
    label j (θ*t) z = zoom j θ (label j t z) := by
  ext i
  by_cases hi : i = j
  · simp [label,zoom,hi]
  simp only [label,zoom,ite_eq_right hi,Real.sqrt_mul hθ.le,
    div_eq_mul_inv,mul_inv_rev,← mul_assoc]

theorem zoom_cont (j : Fin d) (θ : ℝ) : Continuous (zoom j θ) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i = j <;> simp only [zoom,hi,↓reduceIte] <;> fun_prop

theorem time_mul (hθ : 0 < θ) (ht : Tendsto τ atTop (𝓝[>] 0)) :
    Tendsto (fun n => θ*τ n) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [mul_zero] using (Small.zero_time ht).const_mul θ
  filter_upwards [ht.eventually self_mem_nhdsWithin] with n hn
  exact mul_pos hθ hn

theorem ratio_mul (θ : ℝ)
    (hc : Tendsto (fun n => diffusivity (ρ n) j / τ n) atTop (𝓝 c)) :
    Tendsto (fun n => diffusivity (ρ n) j / (θ * τ n)) atTop (𝓝 (c/θ)) := by
  refine (hc.div_const θ).congr' (Eventually.of_forall fun n => ?_)
  simp only [div_eq_mul_inv,mul_inv_rev,← mul_assoc]

theorem label_limit {Z : ℕ → Space d} (hθ : 0 < θ)
    (hv : Tendsto (fun n => label j (τ n) (Z n)) atTop (𝓝 v)) :
    Tendsto (fun n => label j (θ*τ n) (Z n)) atTop (𝓝 (zoom j θ v)) := by
  simp only [label_mul j hθ]
  exact (zoom_cont j θ).continuousAt.tendsto.comp hv

variable [NeZero d]

/-- The extra entropy beyond the determinant contribution is a function
of the two limiting normalized laws. -/
def increment (j : Fin d) (c θ : ℝ) (v : Space d) :=
  H (tangent j (c/θ) (zoom j θ v)) - H (tangent j c v)

def TangentOrder (d : ℕ) [NeZero d] : Prop :=
  ∀ j : Fin d, ∀ c : ℝ, 0 < c → c < 7/25 * relaxationRate d →
    ∀ θ ∈ Ioo (0:ℝ) 1, ∀ v : Space d, increment j c θ v ≤ 0

#print axioms label_limit

end Moving

end
end Landau.Sharp
