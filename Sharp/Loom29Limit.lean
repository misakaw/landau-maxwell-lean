module
public import Sharp.Loom29Map
public import Sharp.Loom29Tensor
public import Sharp.Loom29Stability
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Loom

variable {ι Ω Λ : Type*} [Fintype Ω] [Fintype Λ] [DecidableEq ι]
  {n : ℕ} {s h : ℝ}
  {w : Ω → ℝ} {P Q : Ω → Table ι}
open March (Grid)
variable {T : ℝ} {G : ℕ → Grid T} {g : Grid T}
theorem coeff_tendsto (n : ℕ) (w : Ω → ℝ)
    {R S : ℕ → Ω → Table ι} {r : ℕ → ℝ}
    (hp : Tendsto R atTop (𝓝 P)) (hq : Tendsto S atTop (𝓝 Q))
    (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun j => coeff n w (R j) (S j) (r j)) atTop
      (𝓝 (leading n (meanDrift w Q) (squareField w P))) := by
  rw [← coeff_zero]
  let f : (Ω → Table ι) × (Ω → Table ι) × ℝ → Table (Slots ι n) :=
    fun z => coeff n w z.1 z.2.1 z.2.2
  have hf : Continuous f := by
    apply coeff_cont n w _ _ continuous_snd.snd
    · intro u i j
      exact (continuous_apply j).comp ((continuous_apply i).comp
        ((continuous_apply u).comp continuous_fst))
    · intro u i j
      exact (continuous_apply j).comp ((continuous_apply i).comp
        ((continuous_apply u).comp continuous_snd.fst))
  exact (hf.tendsto (P,Q,0)).comp (hp.prodMk_nhds (hq.prodMk_nhds hr))

theorem root_tendsto (hg : March.Fine G)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {i : ℕ → ℕ}
    (hi : ∀ m, i m < (G (φ m)).size) :
    Tendsto (fun m => Real.sqrt ((G (φ m)).dt (i m))) atTop (𝓝 0) := by
  have hh : Tendsto (fun m => (G (φ m)).dt (i m)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [hφ.eventually (hg _ he)] with m hm
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ((G _).nonneg (hi m))]
    exact hm _ (hi m)
  simpa only [Real.sqrt_zero] using hh.sqrt

variable [Fintype ι]

def generator (n : ℕ) (w : Ω → ℝ) (P Q : ℕ → Ω → Table ι) (g : Grid T) (i : ℕ) :=
  action (coeff n w (P i) (Q i) (Real.sqrt (g.dt i)))

/-- Moments can be provided directly, without enumerating paths. -/
def Propagates (n : ℕ) (g : Grid T) (w : Ω → ℝ) (P Q : ℕ → Ω → Table ι)
    (X : ℕ → Row (Slots ι n)) : Prop :=
  ∀ i, i < g.size → aligned w (P i) ∧
    X (i+1) = applyTo (tensor n w (P i) (Q i) (Real.sqrt (g.dt i))) (X i)

theorem Propagates.evolves {R S : ℕ → Ω → Table ι} {X : ℕ → Row (Slots ι n)}
    (hp : Propagates n g w R S X) : Evolves g (generator n w R S g) X := by
  intro i hi
  rw [(hp _ hi).2,tensor_eq _ (hp _ hi).1,Real.sq_sqrt (g.nonneg hi),← action_eq,update]
  rfl

#print axioms coeff_tendsto
#print axioms Propagates.evolves

end Loom
end
end Landau.Sharp
