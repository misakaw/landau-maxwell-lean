module
public import Sharp.Energy28Value
public import Sharp.Energy28Dense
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

variable {u : Scalar d}

theorem Tails.limit [IsProbabilityMeasure (law u)] (h : Tails (law u))
    (hd : Detect (law u)) (hu : TagFields u)
    (M p : Space d) (r : ℝ) (hf : ContDiff ℝ ∞ f) (hm : ∀ c, MemLp (X c f) 2 (law u)) :
    ∃ (N : ℕ → ℕ) (F : ℕ → Scalar d), (∀ k, Poly (N k) (F k)) ∧
      Tendsto (fun k => ∫ x, budget M p r (F k) x ∂law u) atTop (𝓝 (terminal M p r u f)) := by
  obtain ⟨G,hG,hc⟩ := mem_closure_iff_seq_limit.mp (h.closure hd hf hm)
  have hs (k : ℕ) : ∃ (n : ℕ) (g : Scalar d), Poly n g ∧
      ∀ c, ⇑(G k c) =ᵐ[law u] X c g := hG k
  choose N F he hg using hs
  refine ⟨N,F,he,?_⟩
  have hl := ((continuous_eval M p r hu).tendsto _).comp hc
  rw [evaluate_strip] at hl
  refine hl.congr fun k => ?_
  have eq : G k = strip (fun c => h.lp ((he k).channel c)) := by
    apply PiLp.ext
    intro c
    exact Lp.ext ((hg k c).trans (h.lp ((he k).channel c)).coeFn_toLp.symm)
  change evaluate M p r hu (G k) = _
  rw [eq,evaluate_strip,h.terminal_poly hu M p r (he k)]

namespace Scheme

variable {A : Scheme d} {T : ℝ} {ι : Type*} [Fintype ι]
    {w : ι → ℝ} {ξ : ι → Curve d} {C : ℝ → ℝ}

/-- A single degree may be chosen for all the labels, but there is no
requirement of uniform approximation over varying finite populations. -/
theorem Valid.smooth (h : A.Valid T) (ht : 0 ≤ T) (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, A.Trace (ξ i) T) (hc : A.Account T w ξ C)
    (u : ι → Scalar d) (hu : ∀ i, TagFields (u i)) (he : ∀ i, ξ i T = law (u i))
    (htail : ∀ i, Tails (ξ i T)) (hdet : ∀ i, Detect (ξ i T))
    (f : ι → Scalar d) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hm : ∀ i c, MemLp (X c (f i)) 2 (law (u i))) :
    0 ≤ C T + ∑ i, w i * terminal (A.M T) (A.p T) (A.u T) (u i) (f i) := by
  have hs (i : ι) : ∃ (N : ℕ → ℕ) (F : ℕ → Scalar d), (∀ k, Poly (N k) (F k)) ∧
      Tendsto (fun k => A.value (ξ i) T (F k)) atTop
        (𝓝 (terminal (A.M T) (A.p T) (A.u T) (u i) (f i))) := by
    have : IsProbabilityMeasure (law (u i)) := he i ▸ (hv i).prob T ht
    have hp : Tails (law (u i)) := he i ▸ htail i
    have hd : Detect (law (u i)) := he i ▸ hdet i
    unfold value energy
    rw [he i]
    exact hp.limit hd (hu i) _ _ _ (hf i) (hm i)
  choose N F hN hF using hs
  have hl := (tendsto_finsetSum Finset.univ (fun i _ => (hF i).const_mul (w i))).const_add (C T)
  apply ge_of_tendsto' hl
  intro k
  exact h.polynomial (n:=∑ i, N i k) ht hw hv hc (fun i => F i k)
    fun i => (hN i k).mono (Finset.single_le_sum (f:=fun i => N i k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))

#print axioms Valid.smooth

end Scheme

end Dual

end
end Landau.Sharp
