module
public import Sharp.Energy28Main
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

namespace Scheme

variable {A : Scheme d} {T : ℝ} {ι : Type*} [Fintype ι]
    {w : ι → ℝ} {ξ : ι → Curve d} {C : ℝ → ℝ}

structure Terminal (A : Scheme d) (T : ℝ) (w : ι → ℝ) (ξ : ι → Curve d) (C : ℝ → ℝ) :
    Prop where
  dim : 2 ≤ d
  prob : ∀ i, IsProbabilityMeasure (ξ i T)
  bound : ∀ {n} (f : ι → Scalar d), (∀ i, Poly n (f i)) → 0 ≤ A.total w ξ C T f

theorem Terminal.smooth (h : A.Terminal T w ξ C)
    (u : ι → Scalar d) (hu : ∀ i, TagFields (u i)) (he : ∀ i, ξ i T = law (u i))
    (htail : ∀ i, Tails (ξ i T)) (hdet : ∀ i, Detect (ξ i T))
    (f : ι → Scalar d) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hm : ∀ i c, MemLp (X c (f i)) 2 (law (u i))) :
    0 ≤ C T + ∑ i, w i * terminal (A.M T) (A.p T) (A.u T) (u i) (f i) := by
  have hs (i : ι) : ∃ (N : ℕ → ℕ) (F : ℕ → Scalar d), (∀ k, Poly (N k) (F k)) ∧
      Tendsto (fun k => A.value (ξ i) T (F k)) atTop
        (𝓝 (terminal (A.M T) (A.p T) (A.u T) (u i) (f i))) := by
    have : IsProbabilityMeasure (law (u i)) := he i ▸ h.prob i
    have hp : Tails (law (u i)) := he i ▸ htail i
    have hd : Detect (law (u i)) := he i ▸ hdet i
    unfold value energy
    rw [he i]
    exact hp.limit hd (hu i) _ _ _ (hf i) (hm i)
  choose N F hN hF using hs
  have hl := (tendsto_finsetSum Finset.univ (fun i _ => (hF i).const_mul (w i))).const_add (C T)
  apply ge_of_tendsto' hl
  intro k
  exact h.bound (n:=∑ i, N i k) (fun i => F i k)
    fun i => (hN i k).mono (Finset.single_le_sum (f:=fun i => N i k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))

theorem Terminal.gain (h : A.Terminal T w ξ C)
    (hs : ∑ k, w k = 1)
    (u : ι → Scalar d) (hu : ∀ i, TagFields (u i)) (he : ∀ i, ξ i T = law (u i))
    (htail : ∀ i, Tails (ξ i T)) (hdet : ∀ i, Detect (ξ i T))
    (m : ι → Space d) (hm : ∀ k i, firstMoment (ξ k T) i = m k i) (q b : Space d) :
    2*A.u T * (∑ k, w k * Dual.gain (A.M T) (u k)) ≤ C T +
      balance (A.M T) (A.p T) q b (pool w (fun k => info (u k)))
        (pool w (fun k => Velocity.diagonal (ξ k T))) (pool w (fun k i => (m k i)^2)) (A.u T) := by
  have hp (k : ι) : Tails (law (u k)) := he k ▸ htail k
  have hb := h.smooth u hu he htail hdet (fun k => adjusted (u k) q b (m k))
    (fun k => (offset_poly _ _).smooth.sub (hu k).smooth)
    (fun k => (hp k).adjusted_lp (hu k) _ _ _)
  have hz (k : ι) : w k * terminal (A.M T) (A.p T) (A.u T) (u k)
      (adjusted (u k) q b (m k)) = w k *
        (∑ i, rowValue (A.p T i) (A.u T) (A.M T i) ((1/order d)*others q i-2*q i)
          (q i) (b i) (info (u k) i) (Velocity.diagonal (ξ k T) i) ((m k i)^2)) -
        2*A.u T * (w k * Dual.gain (A.M T) (u k)) := by
    have : IsProbabilityMeasure (law (u k)) := he k ▸ h.prob k
    rw [he k,(hp k).terminal_adjusted h.dim (hu k) _ _ q b _
      (m₀:=m k) (fun i => he k ▸ hm k i),mul_sub,mul_left_comm (w k) (2*A.u T)]
  simp only [hz, Finset.sum_sub_distrib, ← Finset.mul_sum] at hb
  rw [← balance_pool hs]
  linarith only [hb]

#print axioms Terminal.gain

end Scheme

end Dual

end
end Landau.Sharp
