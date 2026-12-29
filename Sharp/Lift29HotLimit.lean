module
public import Sharp.Lift29HotWeight
public import Sharp.Energy28Limit
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat
namespace Hot
open Turn
variable {d n m : ℕ} {x z M p : Space d} {f g : Scalar d} {i j k : Fin d}
  {ν : Curve d} {μ : Measure (Space d)} {t s a b T r P l c v u : ℝ}

variable {w : Scalar d} {W : Form d}

/-- The terminal scalar weight acts on the hot derivative in L².
Its action on non-integrable functions plays no role. -/
def Represented (W : Form d) (μ : Measure (Space d)) :=
  ∃ E : Lp ℝ 2 μ →L[ℝ] ℝ, ∀ f : Scalar d, ∀ hf : MemLp f 2 μ, W f = E (hf.toLp f)

theorem weighted_limit [IsProbabilityMeasure (law w)] (h : Tails (law w))
    (hd : Detect (law w)) (hu : TagFields w) (hw : Represented W (law w))
    (M p : Space d) (r : ℝ) (k : Fin d) (hf : ContDiff ℝ ∞ f)
    (hm : ∀ c, MemLp (X c f) 2 (law w)) :
    ∃ (N : ℕ → ℕ) (F : ℕ → Scalar d), (∀ n, Poly (N n) (F n)) ∧
      Tendsto (fun n => (∫ x, budget M p r (F n) x ∂law w) - 2*W (D k (F n))) atTop
        (𝓝 (Dual.terminal M p r w f - 2*W (D k f))) := by
  obtain ⟨E,hE⟩ := hw
  obtain ⟨G,hG,hc⟩ := mem_closure_iff_seq_limit.mp (h.closure hd hf hm)
  have hs (k : ℕ) : ∃ (n : ℕ) (g : Scalar d), Poly n g ∧
      ∀ c, ⇑(G k c) =ᵐ[law w] X c g := hG k
  choose N F he hg using hs
  refine ⟨N,F,he,?_⟩
  have hl := ((continuous_eval M p r hu).tendsto _).comp hc
  have hi : Continuous (fun U : Bundle (law w) => E (U (.inl k))) :=
    E.continuous.comp (PiLp.continuous_apply _ _ _)
  have hp := (hi.tendsto _).comp hc
  have hh := hl.sub (hp.const_mul 2)
  rw [evaluate_strip] at hh
  rw [hE (D k f) (hm (.inl k))]
  refine hh.congr fun n => ?_
  have eq : G n = strip (fun c => h.lp ((he n).channel c)) := by
    apply PiLp.ext
    intro c
    exact Lp.ext ((hg n c).trans (h.lp ((he n).channel c)).coeFn_toLp.symm)
  change evaluate M p r hu (G n) - 2*E (G n (.inl k)) = _
  rw [eq,evaluate_strip,h.terminal_poly hu M p r (he n),hE (D k (F n)) (h.lp ((he n).dx k))]
  rfl

#print axioms weighted_limit

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
