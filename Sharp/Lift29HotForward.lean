module
public import Sharp.Lift29HotEquation
public import Sharp.Poly28Linear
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

open scoped NNReal
open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]


/-- Local forward solution with a uniform time increment, independent
of the initial vector. The radius of the Picard ball scales with the data. -/
theorem forward_segment (A : ℝ → E →L[ℝ] E) (hc : ContinuousOn A (Icc 0 T))
    (B : ℝ → E) (hb' : ContinuousOn B (Icc 0 T)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → b-a ≤ δ →
      ∀ x : E, ∃ F : ℝ → E, F a = x ∧
        ∀ t ∈ Icc a b, HasDerivWithinAt F (A t (F t) + B t) (Icc a b) t := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hb'
  let K : ℝ≥0 := Real.toNNReal (max M N)
  have hk : 0 ≤ (K:ℝ) := K.coe_nonneg
  refine ⟨1/(3*(K:ℝ)+1),by positivity,?_⟩
  intro a b ha hab hb hd x
  have sub := Icc_subset_Icc ha hb
  have hA (t) (ht : t ∈ Icc a b) : ‖A t‖ ≤ (K:ℝ) :=
    (hM t (sub ht)).trans ((le_max_left _ N).trans (Real.le_coe_toNNReal _))
  have hB (t) (ht : t ∈ Icc a b) : ‖B t‖ ≤ (K:ℝ) :=
    (hN t (sub ht)).trans ((le_max_right M _).trans (Real.le_coe_toNNReal _))
  let r : ℝ≥0 := ‖x‖₊ + 1
  have hr : 0 ≤ (r:ℝ) := r.coe_nonneg
  have hr1 : 1 ≤ (r:ℝ) := by simp [r]
  let t₀ : Icc a b := ⟨a,le_rfl,hab⟩
  have hp : IsPicardLindelof (fun t v => A t v + B t) t₀ 0 (2*r) r (K*(3*r)) K := by
    constructor
    · intro t ht y _ z _
      simpa only [edist_add_right] using
        (((A t).lipschitzWith.weaken (show ‖A t‖₊ ≤ K from hA t ht)) y z)
    · intro y _
      exact ((hc.mono sub).clm_apply continuousOn_const).add (hb'.mono sub)
    · intro t ht y hy
      have hu := mem_closedBall_zero_iff.mp hy
      have hn := ((A t).le_opNorm y).trans (mul_le_mul (hA t ht) hu (norm_nonneg _) hk)
      refine (norm_add_le _ _).trans ?_
      push_cast at hn ⊢
      nlinarith only [hn,hB t ht,mul_le_mul_of_nonneg_left hr1 hk]
    · change ((K * (3*r):ℝ≥0):ℝ) * max (b-a) (a-a) ≤ ((2*r:ℝ≥0):ℝ) - (r:ℝ)
      rw [sub_self,max_eq_left (sub_nonneg.mpr hab)]
      push_cast
      have he := (le_div_iff₀ (by positivity : 0 < 3*(K:ℝ)+1)).mp hd
      nlinarith only [hr,mul_le_mul_of_nonneg_right he hr,
        mul_nonneg (sub_nonneg.mpr hab) hr]
  have hx : x ∈ closedBall (0:E) (r:ℝ) := mem_closedBall_zero_iff.mpr (by simp [r])
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt hx


omit [CompleteSpace E] in
/-- Paste two forward segments. Both one-sided derivatives at a common
endpoint have exactly the same right hand side there. -/
theorem paste {F G : ℝ → E} {D : ℝ → E → E} (ha : 0 ≤ a) (hab : a ≤ b)
    (he : G a = F a)
    (hf : ∀ t ∈ Icc 0 a, HasDerivWithinAt F (D t (F t)) (Icc 0 a) t)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt G (D t (G t)) (Icc a b) t) :
    ∃ H : ℝ → E, H 0 = F 0 ∧
      ∀ t ∈ Icc 0 b, HasDerivWithinAt H (D t (H t)) (Icc 0 b) t := by
  let H : ℝ → E := fun t => if t ≤ a then F t else G t
  have hl : EqOn H F (Icc 0 a) := fun t ht => ite_eq_left ht.2
  have hr : EqOn H G (Icc a b) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl|hst
    · exact (ite_eq_left le_rfl).trans he.symm
    exact ite_eq_right hst.not_ge
  have hL (t) (ht : t ∈ Icc 0 a) : HasDerivWithinAt H (D t (H t)) (Icc 0 a) t := by
    rw [hl ht]
    exact (hf _ ht).congr_of_mem (fun _ hx => hl hx) ht
  have hR (t) (ht : t ∈ Icc a b) : HasDerivWithinAt H (D t (H t)) (Icc a b) t := by
    rw [hr ht]
    exact (hg _ ht).congr_of_mem (fun _ hx => hr hx) ht
  refine ⟨H,hl ⟨le_rfl,ha⟩,?_⟩
  intro t ht
  rcases lt_trichotomy t a with hs|rfl|hs
  · apply (hL t ⟨ht.1,hs.le⟩).mono_of_mem_nhdsWithin
    exact mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs))) (fun _ hx => ⟨hx.1.1,le_of_lt hx.2⟩)
  · rw [← Icc_union_Icc_eq_Icc ha hab]
    exact (hL _ ⟨ha,le_rfl⟩).union (hR _ ⟨le_rfl,hab⟩)
  apply (hR t ⟨hs.le,ht.2⟩).mono_of_mem_nhdsWithin
  exact mem_of_superset (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs))) (fun _ hx => ⟨le_of_lt hx.2,hx.1.2⟩)

theorem forward (A : ℝ → E →L[ℝ] E) (hc : ContinuousOn A (Icc 0 T))
    (B : ℝ → E) (hb' : ContinuousOn B (Icc 0 T)) (hT : 0 ≤ T) :
    ∃ F : ℝ → E, F 0 = 0 ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt F (A t (F t) + B t) (Icc 0 T) t := by
  obtain ⟨δ,hδ,H⟩ := forward_segment A hc B hb'
  apply segment_induction hT hδ (fun r => ∃ F : ℝ → E, F 0 = 0 ∧
    ∀ t ∈ Icc 0 r, HasDerivWithinAt F (A t (F t) + B t) (Icc 0 r) t)
  · exact H 0 0 le_rfl le_rfl hT (by linarith) 0
  rintro a b ha hab hb hd ⟨F,h₀,hf⟩
  obtain ⟨G,he,hg⟩ := H a b ha hab hb hd (F a)
  obtain ⟨K,hk,hk'⟩ := paste (D:=fun t x => A t x + B t) ha hab he hf hg
  exact ⟨K,hk.trans h₀,hk'⟩

#print axioms forward

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
