module
public import Sharp.PeakSample28
public import Sharp.PeakConverge28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Peak

open Landau.Velocity.Atom Landau.Dynamics

variable {m : ℕ} {A : Cloud (Fin m) d}


variable [NeZero d] {x : Point m d} {τ : ℕ → ℝ}

/-- At arbitrary moving positive times, approximate maximizers have a
subsequence whose limiting Fisher value is the limit of the suprema. -/
theorem section_subsequence (hd : 2 ≤ d) (ht : 0 < t) (hτ : Tendsto τ atTop (𝓝 t))
    (hp : ∀ n, 0 < τ n) :
    ∃ m : ℕ, m ≤ d*d+d+2 ∧ ∃ x : Point m d, Approachable x ∧
      ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
        Tendsto (fun n => scaledSupremum d (τ (φ n))) atTop (𝓝 (value x t)) := by
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  obtain ⟨ρ,hs,hf,h⟩ := sampling hd E hp
  obtain ⟨m,hm,x,hx,φ,B,hφ,hB,hu⟩ := compact_labels hs hf
  have hb (n : ℕ) : Standard (B n).start := (hB n).symm ▸ hs _
  have hv := convergence hd E hb hu ht (hτ.comp hφ)
  refine ⟨m,hm,x,hx,φ,hφ,?_⟩
  have hh := (h.comp hφ).add hv
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards with n
  simp only [Function.comp_apply,hB,sub_add_cancel]

/-- The original pointwise supremum over smooth solutions is a maximum
on a finite union of compactified label spaces. -/
theorem section_max (hd : 2 ≤ d) (ht : 0 < t) :
    ∃ m : ℕ, m ≤ d*d+d+2 ∧ ∃ x : Point m d, Approachable x ∧
      value x t = scaledSupremum d t := by
  obtain ⟨m,hm,x,hx,φ,_,h⟩ := section_subsequence hd ht
    (τ := fun _ => t) tendsto_const_nhds (fun _ => ht)
  exact ⟨m,hm,x,hx,tendsto_nhds_unique h tendsto_const_nhds⟩

/-- No compactness in the space of smooth initial data is needed. -/
theorem continuous_section (hd : 2 ≤ d) (ht : 0 < t) : ContinuousAt (scaledSupremum d) t := by
  apply tendsto_order.2
  constructor
  · intro c hc
    obtain ⟨E,_,_,_⟩ := universal_realization hd
    obtain ⟨ρ,hs,hf,hh⟩ := below_sup hd E ht hc
    obtain ⟨k,A,he⟩ := with_labels hs hf
    rw [← he] at hh hs
    rw [← code_eq hd E hs ht] at hh
    by_contra hn
    obtain ⟨τ,hτ,hbad⟩ := exists_seq_forall_of_frequently
      ((not_eventually.mp hn).and_eventually (lt_mem_nhds ht))
    have hu := convergence hd E (B := fun _ => A) (fun _ => hs) tendsto_const_nhds ht hτ
    obtain ⟨n,hn'⟩ := (hu.eventually (lt_mem_nhds hh)).exists
    exact (hbad n).1 (lt_of_lt_of_le hn' (Small.atomic_upper E hd (hbad n).2 hs))
  · intro c hc
    by_contra hn
    obtain ⟨τ,hτ,hbad⟩ := exists_seq_forall_of_frequently
      ((not_eventually.mp hn).and_eventually (lt_mem_nhds ht))
    obtain ⟨m,_,x,hx,φ,_,h⟩ := section_subsequence hd ht hτ (fun n => (hbad n).2)
    obtain ⟨n,hn'⟩ := (h.eventually (gt_mem_nhds ((section_upper hd hx ht).trans_lt hc))).exists
    exact (hbad (φ n)).1 hn'

#print axioms section_max
#print axioms continuous_section

end Peak

end
end Landau.Sharp
