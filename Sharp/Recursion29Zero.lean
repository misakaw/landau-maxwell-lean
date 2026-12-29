module
public import Sharp.Recursion29Input
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Recursion
variable {d : ℕ}

open Loom (Row Table Slots atWord applyTo)
open scoped BigOperators
variable {ι α β : Type*} {f g : Row ι → ℝ}
open Flex (Mat)
open Roll (Sign)
open Hinge (Fixed pull)
open scoped Matrix
variable {O A B : Mat d} {k i j : Fin d} {x u : Space d}
    {F : Space d → ℝ}
open March (Grid)
open Branch (Word)
open Roll (Pair)
open Hinge (course course_fixed node root)
variable {T r : ℝ} {G : ℕ → Grid T}
    {C : ∀ n, Word (G n).size (Pair d)}
    {φ i₀ : ℕ → ℕ}
variable {P Q R S : Batch d ι} {p q : Limit d ι}
    {g₁ : ℕ → ℕ → Mat d} {ξ δ : ℝ} {a : ℕ → ℝ}
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open Hinge (Coefs atStep stepSlope gain relative_mem)
open Intrinsic (entries variation initial)
variable {v : ℝ} {z : Space d} {θ : ℝ}
def endpoint (k : Fin d) (G : ℕ → Grid T) (C : ∀ n, Word (G n).size (Pair d))
    (x : Space d) (δ : ℝ) (a : ℕ → ℝ) (n i : ℕ) : Data d :=
  (root d (G n) i,atStep d (G n) δ (a n) i,0,
    gain d T (node d (G n) i) (root d (G n) i) • ((axes k G C n i)ᵀ *ᵥ x))

def endpointAt (T δ : ℝ) (x : Space d) (r : ℝ) (O : Mat d) : Data d :=
  (0,initial d (δ/scale T) r,0,gain d T r 0 • (Oᵀ *ᵥ x))

def reference (k : Fin d) (G : ℕ → Grid T) (C : ∀ n, Word (G n).size (Pair d))
    (x : Space d) (δ : ℝ) (n i : ℕ) :=
  endpointAt T δ x (node d (G n) i) (axes k G C n i)

theorem gain_cont (hd : 4 ≤ d) (hT : 0 < T) (hr : r ∈ Icc (0:ℝ) 1) :
    ContinuousAt (fun p : ℝ × ℝ => gain d T p.1 p.2) (r,0) := by
  have hv := Intrinsic.diff_pace (X:=fun _ => scale T) (R:=Prod.fst)
    (H:=fun z : ℝ × ℝ => z.2^2) (p:=(r,0)) hd contDiffAt_const
    (by fun_prop) (by fun_prop) (Intrinsic.zero_valid (Hinge.scale_valid hT) hr)
  exact (continuousAt_const.mul hv.continuousAt.sqrt).div_const _

theorem gain_limit (hd : 4 ≤ d) (hT : 0 < T) (hr : r ∈ Icc (0:ℝ) 1)
    (x : Space d) {R U : ℕ → ℝ} {V : ℕ → Mat d}
    (ht : Tendsto R atTop (𝓝 r)) (hu : Tendsto U atTop (𝓝 0))
    (hv : Tendsto V atTop (𝓝 O)) :
    Tendsto (fun m => gain d T (R m) (U m) • ((V m)ᵀ *ᵥ x)) atTop
      (𝓝 (gain d T r 0 • (Oᵀ *ᵥ x))) := by
  have hc : Continuous (fun M : Mat d => Mᵀ *ᵥ x) := by fun_prop
  exact ((gain_cont hd hT hr).tendsto.comp
    (ht.prodMk_nhds hu)).smul ((hc.tendsto O).comp hv)

theorem endpoint_tends (hd : 4 ≤ d) (hT : 0 < T)
    (hδ : δ ∈ Icc (0:ℝ) (scale T)) (hg : March.Fine G)
    (ha : Tendsto a atTop (𝓝 0)) (k : Fin d)
    (C : ∀ n, Word (G n).size (Pair d)) (x : Space d) :
    Tends k G C (endpoint k G C x δ a) (endpointAt T δ x) := by
  intro φ hφ i hi r hr O _ ht hv
  have hu := root_limit hd hT hg hφ hi
  have he := Intrinsic.initial_limit hd (relative_mem hT hδ) hr (ha.comp hφ) ht hu
  exact hu.prodMk_nhds (he.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
    (gain_limit hd hT hr x ht hu hv)))

theorem reference_tends (hd : 4 ≤ d) (hT : 0 < T) (k : Fin d)
    (C : ∀ n, Word (G n).size (Pair d)) (x : Space d) (δ : ℝ) :
    Tends k G C (reference k G C x δ) (endpointAt T δ x) := by
  intro φ _ i _ r hr O _ ht hv
  have hc : Continuous (fun r => initial d (δ/scale T) r) := by
    apply continuous_pi
    intro b
    cases b <;> simp only [initial] <;> fun_prop
  exact tendsto_const_nhds.prodMk_nhds (((hc.tendsto _).comp ht).prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds (gain_limit hd hT hr x ht tendsto_const_nhds hv)))

#print axioms endpoint_tends
#print axioms reference_tends

end Recursion
end
end Landau.Sharp
