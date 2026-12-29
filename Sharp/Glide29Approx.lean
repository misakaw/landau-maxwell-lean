module
public import Sharp.Glide29Action
public import Sharp.Lift29HotLimit
public import Sharp.MovingDensity28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Glide
variable {d : ℕ}

open Landau.Velocity.LocalLimit
variable {f g b a p q : Space d → ℝ} {c h t K : ℝ} {k : Fin d}
variable {z : Space d → ℝ} {r s L M C A : ℝ}
variable {F P : ℕ → Space d → ℝ}
open Landau.Sharp.Dual Dual.SplitHeat Landau.Velocity.Atom Landau.Angular
variable {u : Space d → ℝ} {W : Hot.Form d} {V : ℕ → ℝ}

theorem smooth_law [IsProbabilityMeasure (law u)] (hu : ContDiff ℝ ∞ u)
    (hp : MemLp (D k u) 2 (law u)) :
    Smooth k (densityOf u) (D k u) := by
  have hi := (law_integrable hu).mp (integrable_const (μ:=law u) (1:ℝ))
  refine ⟨fun _ => (Real.exp_pos _).le,by change Integrable (fun x => Real.exp (u x)); simpa using hi,
    (law_integrable hu).mp (hp.integrable (by norm_num)),?_⟩
  intro x
  have hh : HasDerivAt (fun s : ℝ => x+s • e k) (e k) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (e k)).const_add x
  have hf := ((hu.exp.differentiable (by simp)) x).hasFDerivAt
  have he : x+(0:ℝ) • e k = x := by simp
  have hs : HasFDerivAt (densityOf u) (fderiv ℝ (densityOf u) x) (x+(0:ℝ) • e k) := by
    rw [he]
    exact hf
  have hl := (hs.comp 0 hh).hasDerivAt
  rw [show derivMass (densityOf u) (D k u) x = D k (densityOf u) x from (D_exp k x hu).symm]
  simpa [Function.comp_def, D] using hl

theorem loss_of_norm (hu : ContDiff ℝ ∞ u)
    (hp : MemLp p 2 (law u)) (hz : MemLp z 2 (law u))
    (he : ‖hp.toLp p - hz.toLp z‖^2 ≤ s) :
    Bound (loss (densityOf u) p z) s := by
  have hd : MemLp (fun x => p x-z x) 2 (law u) := hp.sub hz
  have hi := (memLp_two_iff_integrable_sq hd.aestronglyMeasurable).mp hd
  have hx : hp.toLp p - hz.toLp z = hd.toLp _ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (hp.toLp p) (hz.toLp z),hp.coeFn_toLp,
      hz.coeFn_toLp,hd.coeFn_toLp] with x h₁ h₂ h₃ h₄
    rw [h₁,Pi.sub_apply,h₂,h₃,h₄]
  rw [hx,toLp_norm_sq,law_integral hu] at he
  exact ⟨(law_integrable hu).mp hi,he⟩

#print axioms smooth_law
#print axioms loss_of_norm

end Glide
end
end Landau.Sharp
