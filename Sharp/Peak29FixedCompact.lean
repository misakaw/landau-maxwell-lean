module
public import Sharp.Peak29FixedLine
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Peak

open Landau.Velocity.Atom

variable {m d : ℕ}

namespace Fixed
open Landau.Dynamics
variable {t a b c r δ : ℝ} {ν : Curve d} {x : Point m d}

open Landau.Sharp.Dual Landau.Sharp.Dual.SplitHeat
variable [NeZero d]

/-- Compactness of atomic data and preservation of the degenerate axis. -/
theorem limit_line (hd : 4 ≤ d) {i : Fin d} (E : Experiment d)
    {A : ℕ → Cloud (Fin m) d} (hs : ∀ n, Standard (A n).start)
    (hc : Tendsto (fun n => code (A n)) atTop (𝓝 x))
    {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝 t)) (ht : t ∈ Ioc (0:ℝ) (1/5))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (ha : ∀ n, diffusivity (A n).start i ≤ ε n)
    (hb : ∀ n, (d:ℝ)+1 < ScaledD (E.pathLaw (A n).start) (τ n)+scale (τ n)/50) :
    False := by
  have hd' : 2 ≤ d := by omega
  have hx : Approachable x := ⟨A,hs,hc⟩
  have hl : Tendsto (fun n => diffusivity (A n).start i) atTop (𝓝 (Thin.delta x i)) := by
    simpa only [Function.comp_def,Thin.delta_code] using ((Thin.delta_cont i).tendsto x).comp hc
  have he : Thin.delta x i = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto hl hε (Eventually.of_forall ha))
      (ge_of_tendsto hl (Eventually.of_forall fun n => (hs n).diffusivity_nonneg hd' i))
  have h := line_value hd hx.valid he ht
  have hv := convergence hd' E hs hc ht.1 hτ
  have hr := ((Chord.scale_ode t).continuousAt.tendsto.comp hτ).div_const 50
  have hh := ge_of_tendsto (hv.add hr) (Eventually.of_forall fun n => (hb n).le)
  linarith only [h,hh,Rectangle.positive ht.1]

#print axioms limit_line

end Fixed
end Peak
end
end Landau.Sharp
