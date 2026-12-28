module
public import Sharp.Poly28Product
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

/-- Polynomial moment equations, including continuity at the initial time. -/
structure Law (M : ℝ → Space d) (ν : Curve d) : Prop where
  integrable : ∀ {n} {f : Space d → ℝ}, Poly n f → ∀ t, 0 ≤ t → Integrable f (ν t)
  continuous : ∀ {n} {f : Space d → ℝ}, Poly n f →
    ContinuousOn (fun t => ∫ v, f v ∂ν t) (Ici 0)
  derivative : ∀ {n} {f : Space d → ℝ}, Poly n f → ∀ t, 0 < t →
    HasDerivAt (fun t => ∫ v, f v ∂ν t) (∫ v, Velocity.backward (M t) f v ∂ν t) t

variable {M : ℝ → Space d} {F G : ℝ → Space d → ℝ} {S : Set ℝ}

theorem Jet.integrable (h : Jet S t F f) (hl : Law M ν) (hs : 0 ≤ s) :
    Integrable (F s) (ν s) :=
  hl.integrable (h.poly s).choose_spec s hs

theorem Jet.dot_integrable (h : Jet S t F f) (hl : Law M ν) (ht : 0 ≤ t) :
    Integrable f (ν t) := hl.integrable h.dot.choose_spec _ ht

theorem Jet.mean_cont (h : Jet S t F f) (hl : Law M ν)
    (hs : S ⊆ Ici 0) (ht : t ∈ S) :
    ContinuousWithinAt (fun s => ∫ v, F s v ∂ν s) S t := by
  induction h with
  | @term c a n f hc hf =>
    simp only [integral_const_mul]
    exact hc.continuousWithinAt.mul ((hl.continuous hf).mono hs t ht)
  | add ha hb ih ik =>
    exact (ih.add ik).congr
      (fun _ hu => integral_add (ha.integrable hl (hs hu)) (hb.integrable hl (hs hu)))
      (integral_add (ha.integrable hl (hs ht)) (hb.integrable hl (hs ht)))

theorem Jet.mean_diff (h : Jet S t F f) (hl : Law M ν)
    (hs : S ⊆ Ici 0) (ht : t ∈ S) (hp : 0 < t) :
    HasDerivWithinAt (fun s => ∫ v, F s v ∂ν s)
      ((∫ v, f v ∂ν t) + ∫ v, Velocity.backward (M t) (F t) v ∂ν t) S t := by
  induction h with
  | @term c a n f hc hf =>
    have he : Velocity.backward (M t) (fun v => c t * f v) =
        fun v => c t * Velocity.backward (M t) f v := by
      let p : Trial d n := ⟨f,hf⟩
      have hk := congrArg Subtype.val (map_smul (op n (M t)) (c t) p)
      rw [op_val] at hk
      change Velocity.backward (M t) (fun v => c t * f v) = c t • (op n (M t) p).val at hk
      rw [op_val] at hk
      exact hk
    simp only [he,integral_const_mul]
    exact hc.mul (hl.derivative hf _ hp).hasDerivWithinAt
  | @add F G f g ha hb ih ik =>
    obtain ⟨n,hn⟩ := ha.poly t
    obtain ⟨m,hm⟩ := hb.poly t
    let p : Trial d (max n m) := ⟨F t,hn.mono (le_max_left _ _)⟩
    let q : Trial d (max n m) := ⟨G t,hm.mono (le_max_right _ _)⟩
    have hk := congrArg Subtype.val (map_add (op _ (M t)) p q)
    rw [op_val,Submodule.coe_add,Submodule.coe_add,op_val,op_val] at hk
    change Velocity.backward (M t) (fun v => F t v + G t v) =
      fun v => Velocity.backward (M t) (F t) v + Velocity.backward (M t) (G t) v at hk
    rw [hk,integral_add (ha.dot_integrable hl hp.le) (hb.dot_integrable hl hp.le),
      integral_add (hl.integrable (hn.backward _) _ hp.le) (hl.integrable (hm.backward _) _ hp.le),
      add_add_add_comm]
    exact (ih.add ik).congr_of_mem (fun s hu =>
      integral_add (ha.integrable hl (hs hu)) (hb.integrable hl (hs hu))) ht

#print axioms Jet.mean_cont
#print axioms Jet.mean_diff

end Dual

end
end Landau.Sharp
