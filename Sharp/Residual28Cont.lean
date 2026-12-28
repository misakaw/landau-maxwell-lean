module
public import Sharp.Residual28Rate
public import Sharp.Drift28Clock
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

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

namespace Delta

variable {R : Clock} {G : Gauge} {k : Fin d} {p : Space d} {T : ℝ}

def Initial (R : Clock) (G : Gauge) (μ : Measure (Space d)) (k : Fin d) :=
  ∀ i, ∃ a : ℝ, Tendsto (fun s => α μ k s (R.u s) (G.H s) G.κ i)
    (𝓝[>] (0:ℝ)) (𝓝 a)

theorem initial_of_positive (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 ≤ T)
    (hR : R.Valid T) (hG : G.Valid (R.scheme μ k p T) T)
    (hp : ∀ i, 0 < diffusivity μ i) : Initial R G μ k :=
  fun i => alpha_limit hd hs k i (hR.derivative _ ⟨le_rfl,ht⟩)
    (hG.derivative _ ⟨le_rfl,ht⟩) hR.initial hG.initial (hp i) _

theorem floor_cont (hd : 2 ≤ d) (hs : Standard μ)
    (hR : R.Valid T) (hG : G.Valid (R.scheme μ k p T) T)
    (hi : Initial R G μ k) (i : Fin d) :
    ContinuousOn (fun s => floor μ k s (R.u s) (G.H s) G.κ i) (Icc 0 T) := by
  intro s h
  rcases h.1.eq_or_lt with he|he
  · subst s
    obtain ⟨a,ha⟩ := hi i
    have hv := (clockVar_deriv μ 0 i).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
    have hl : ContinuousAt (fun t => β k (R.u t) G.κ i) 0 :=
      (continuousAt_const.mul (hR.derivative 0 h).continuousAt).add continuousAt_const
    have hb := ((hl.pow 2).mul (Ray.meanSq_hasDerivAt μ i 0).continuousAt).tendsto
    have hh := ((ha.pow 2).mul hv).add (hb.mono_left nhdsWithin_le_nhds)
    have hu : ContinuousWithinAt (fun t => floor μ k t (R.u t) (G.H t) G.κ i)
        (Ioi 0) 0 := by
      change Tendsto _ _ (𝓝 (floor μ k 0 (R.u 0) (G.H 0) G.κ i))
      rw [floor,var_zero,mul_zero,zero_add]
      simp only [var_zero,mul_zero,zero_add,Pi.mul_apply,Pi.pow_apply] at hh
      exact hh
    refine hu.insert.mono ?_
    intro x hx
    rcases hx.1.eq_or_lt with ha|ha
    · exact Set.mem_insert_iff.mpr (Or.inl ha.symm)
    exact Set.mem_insert_iff.mpr (Or.inr ha)
  exact (floor_diff hd hs k i (hR.derivative s h) (hG.derivative s h) he
    G.κ).continuousAt.continuousWithinAt

#print axioms floor_cont

end Delta

end Dual

end
end Landau.Sharp
