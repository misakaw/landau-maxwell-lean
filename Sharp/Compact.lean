module
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace Landau.Sharp
open Set
set_option autoImplicit false

/-- Compactness supplies one covariance margin on a closed time band.
The temperature is the largest eigenvalue and V is the scaled production. -/
theorem compact_band {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X}
    {temp : X → ℝ} {V : ℝ × X → ℝ} {a b d : ℝ}
    (hK : IsCompact K) (hT : ContinuousOn temp K)
    (hv : ContinuousOn V (Icc a b ×ˢ K)) (ht : ∀ x ∈ K, temp x ≤ d)
    (hr : ∀ x ∈ K, temp x = d → ∀ t ∈ Icc a b, V (t,x) < d+1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, d-ε ≤ temp x → ∀ t ∈ Icc a b, V (t,x) < d+1 := by
  let C := Icc a b ×ˢ K
  let B := {p ∈ C | d+1 ≤ V p}
  have hC : IsCompact C := isCompact_Icc.prod hK
  have hB : IsCompact B := by
    have hs := hC.isClosed.isClosed_le (continuousOn_const (c := d+1)) hv
    exact hC.of_isClosed_subset hs (fun _ h => h.1)
  have hc : ContinuousOn (fun p : ℝ × X => temp p.2) B :=
    hT.comp continuousOn_snd (fun _ h => h.1.2)
  by_cases hne : B.Nonempty
  · obtain ⟨⟨τ,y⟩,⟨⟨hτ,hy⟩,hbad⟩,hmax⟩ := hB.exists_isMaxOn hne hc
    have hy' : temp y < d := lt_of_le_of_ne (ht y hy)
      (fun he => (hr y hy he τ hτ).not_ge hbad)
    refine ⟨(d-temp y)/2, by linarith, ?_⟩
    intro x hx htemp t htt
    by_contra! hn
    have hle : temp x ≤ temp y := hmax (show (t,x) ∈ B from ⟨⟨htt,hx⟩,hn⟩)
    linarith
  refine ⟨1,zero_lt_one,?_⟩
  intro x hx _ t htt
  exact lt_of_not_ge (fun h => hne ⟨(t,x),⟨htt,hx⟩,h⟩)

#print axioms compact_band
end Landau.Sharp
