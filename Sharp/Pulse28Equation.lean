module
public import Sharp.Pulse28Balance
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Pulse

open Landau.Dynamics Landau.Velocity.Atom AngleLaw28

variable {p z x y u δ τ R : ℝ} {k X : Space 2}

variable {ξ : Curve 2} {T : ℝ}

theorem matrix_allowed (hd : δ ∈ Ioo (0:ℝ) 1) (t : ℝ) (ht : 0 ≤ t) :
    Allowed (PlaneTilt.matrix 0 δ t) := by
  obtain ⟨hs,he,_⟩ := PlaneTilt.example_correct 0 hd
  rw [← PlaneTilt.matrix_identity hs he]
  exact hs.prescribed_allowed (by decide) ht

theorem complex_balance (hd : δ ∈ Ioo (0:ℝ) 1)
    (hl : LinearLaw (PlaneTilt.matrix 0 δ) ξ) (k : Space 2)
    (hb : 0 ≤ b) (hc : ContinuousOn (fun t => expected δ t 0 k (ξ t)) (Icc 0 b)) :
    transform (ξ b) k-transform (ξ 0) k = ∫ t in 0..b, expected δ t 0 k (ξ t) := by
  apply split_balance (F:=fun t => transform (ξ t) k)
    (G:=fun t => expected δ t 0 k (ξ t)) hb hc _ _
    (cosine_fourier_weak hl (matrix_allowed hd) k hb)
    (sine_fourier_weak hl (matrix_allowed hd) k hb)
  · intro t ht
    have := hl.prob t ht
    exact transform_split ξ t k
  intro t ht
  have := hl.prob t ht
  exact expected_zero (Ioo_subset_Icc_self hd) ht (hl.second t ht) k

theorem complex_interval (hd : δ ∈ Ioo (0:ℝ) 1)
    (hl : LinearLaw (PlaneTilt.matrix 0 δ) ξ) (k : Space 2)
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : ContinuousOn (fun t => expected δ t 0 k (ξ t)) (Icc 0 b)) :
    transform (ξ b) k-transform (ξ a) k = ∫ t in a..b, expected δ t 0 k (ξ t) :=
  split_interval (F:=fun t => transform (ξ t) k) ha hab hc fun _ ht hu =>
    complex_balance hd hl k ht (hc.mono (Icc_subset_Icc le_rfl hu))

theorem cont_base (hj : ContinuousOn (joined ξ δ) (domain T R)) :
    ContinuousOn (fun p : ℝ × Space 2 => expected δ p.1 0 p.2 (ξ p.1))
      (Icc 0 T ×ˢ frequencies R) := by
  let emb : ℝ × Space 2 → Params := fun p => (0,p)
  have he : Continuous emb := continuous_const.prodMk continuous_id
  have hm : MapsTo emb (Icc 0 T ×ˢ frequencies R) (domain T R) :=
    fun _ hp => ⟨⟨le_rfl,zero_le_one⟩,hp⟩
  exact hj.comp he.continuousOn hm

#print axioms complex_balance
#print axioms complex_interval
#print axioms cont_base

end Pulse

end
end Landau.Sharp
