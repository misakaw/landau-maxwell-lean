module
public import Sharp.Energy28Pool
public import Sharp.Energy28Limit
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

theorem Valid.gain (h : A.Valid T) (ht : 0 ≤ T) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ k, w k = 1) (hv : ∀ i, A.Trace (ξ i) T) (hc : A.Account T w ξ C)
    (u : ι → Scalar d) (hu : ∀ i, TagFields (u i)) (he : ∀ i, ξ i T = law (u i))
    (htail : ∀ i, Tails (ξ i T)) (hdet : ∀ i, Detect (ξ i T))
    (m : ι → Space d) (hm : ∀ k i, firstMoment (ξ k T) i = m k i) (q b : Space d) :
    2*A.u T * (∑ k, w k * Dual.gain (A.M T) (u k)) ≤ C T +
      balance (A.M T) (A.p T) q b (pool w (fun k => info (u k)))
        (pool w (fun k => Velocity.diagonal (ξ k T))) (pool w (fun k i => (m k i)^2)) (A.u T) := by
  have hp (k : ι) : Tails (law (u k)) := he k ▸ htail k
  have hb := h.smooth ht hw hv hc u hu he htail hdet (fun k => adjusted (u k) q b (m k))
    (fun k => (offset_poly _ _).smooth.sub (hu k).smooth)
    (fun k => (hp k).adjusted_lp (hu k) _ _ _)
  have hz (k : ι) : w k * terminal (A.M T) (A.p T) (A.u T) (u k)
      (adjusted (u k) q b (m k)) = w k *
        (∑ i, rowValue (A.p T i) (A.u T) (A.M T i) ((1/order d)*others q i-2*q i)
          (q i) (b i) (info (u k) i) (Velocity.diagonal (ξ k T) i) ((m k i)^2)) -
        2*A.u T * (w k * Dual.gain (A.M T) (u k)) := by
    have : IsProbabilityMeasure (law (u k)) := he k ▸ (hv k).prob T ht
    rw [he k,(hp k).terminal_adjusted h.dim (hu k) _ _ q b _
      (m₀:=m k) (fun i => he k ▸ hm k i),mul_sub,mul_left_comm (w k) (2*A.u T)]
  simp only [hz, Finset.sum_sub_distrib, ← Finset.mul_sum] at hb
  rw [← balance_pool hs]
  linarith only [hb]

#print axioms Valid.gain

end Scheme

end Dual

end
end Landau.Sharp
