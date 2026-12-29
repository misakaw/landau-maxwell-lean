module
public import Sharp.Recursion29Matching
public import Sharp.Loom29Projection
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
variable [Fintype ι] [DecidableEq ι]

def infinitesimal (n : ℕ) (k : Fin d) (p q : Field d ι) :=
  Loom.action (Loom.leading n
    (Loom.meanDrift (uniform (Sign d)) (sample k 1 q))
    (Loom.squareField (uniform (Sign d)) (sample k 1 p)))

theorem infinitesimal_limit {U V : Field d ι} (n : ℕ) (hd : 4 ≤ d)
    (hp : First U) (hq : Second k V) (ho : Fixed k O)
    {W Z : ℕ → Sign d → Table ι} {b : ℕ → ℝ}
    (hu : Tendsto W atTop (𝓝 (sample k O U)))
    (hv : Tendsto Z atTop (𝓝 (sample k O V)))
    (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun m => Loom.action (Loom.coeff n (uniform (Sign d)) (W m) (Z m) (b m)))
      atTop (𝓝 (infinitesimal n k U V)) := by
  have h := Loom.coeff_tendsto n (uniform (Sign d)) hu hv hb
  rw [hq.drift ho,hp.square (by omega) ho] at h
  exact (Loom.action.continuous.tendsto _).comp h

theorem limiting (n : ℕ) (hd : 4 ≤ d) (hT : 0 < T) (hg : March.Fine G)
    (hP : Near k G C P p) (hQ : Near k G C Q q)
    (hp : ∀ r ∈ Icc (0:ℝ) 1, ∀ O, Fixed k O → First (p r O))
    (hq : ∀ r ∈ Icc (0:ℝ) 1, ∀ O, Fixed k O → Second k (q r O))
    {L : ℝ → Row (Slots ι n) →L[ℝ] Row (Slots ι n)}
    (hL : ContinuousOn L (Icc 0 1))
    (he : ∀ r ∈ Icc (0:ℝ) 1, ∀ O, Fixed k O → infinitesimal n k (p r O) (q r O) = L r) :
    let H := fun m => Intrinsic.grid hd hT (G m)
    Loom.Paired H (Loom.operators n H (uniform (Sign d)) (moving k G C P) (moving k G C Q))
      (fun m i => L ((H m).time i)) := by
  intro H φ hφ j hj
  let v (m : ℕ) := axes k G C (φ m) (j m)
  obtain ⟨ψ,hψ,r,hr,O,ho,ht,hv⟩ := Hinge.frames_subseq (G:=G) (φ:=φ) (i₀:=j)
    (v:=v) hd hT k hj (fun _ => course_fixed _ _ _ _)
  have hj' (m : ℕ) : (j ∘ ψ) m < (G ((φ ∘ ψ) m)).size := hj _
  have hn {A : Batch d ι} {a : Limit d ι} (ha : Near k G C A a) :=
    sample_tendsto k (ha (hφ.comp hψ) hj' hr ho ht hv) hv
  have hb := (Loom.root_tendsto (Intrinsic.fine hd hT hg) hφ hj).comp hψ
  have h₀ := infinitesimal_limit n hd (hp r hr O ho) (hq r hr O ho)
    ho (hn hP) (hn hQ) hb
  rw [he r hr O ho] at h₀
  refine ⟨ψ,hψ,L r,h₀,?_⟩
  have hv' := tendsto_nhdsWithin_iff.mpr ⟨ht,
    (show ∀ᶠ i in atTop, node d (G (φ (ψ i))) (j (ψ i)) ∈ Icc (0:ℝ) 1 from
      Eventually.of_forall fun i => (H (φ (ψ i))).mem (hj' i).le)⟩
  exact (hL r hr).tendsto.comp hv'

#print axioms limiting

end Recursion
end
end Landau.Sharp
