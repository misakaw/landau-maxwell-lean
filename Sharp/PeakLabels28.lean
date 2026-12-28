module
public import Sharp.PeakLaw28
public import Sharp.TagSupport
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


def relabel {ι : Type} [Fintype ι] (C : Cloud ι d) (e : Fin m ≃ ι) : Cloud (Fin m) d where
  z := fun k => C.z (e k)
  p := fun k => C.p (e k)
  distinct := C.distinct.comp e.injective
  positive := fun k => C.positive (e k)
  total := (e.sum_comp C.p).trans C.total

theorem relabel_start {ι : Type} [Fintype ι] (C : Cloud ι d) (e : Fin m ≃ ι) :
    (relabel C e).start = C.start :=
  e.sum_comp (fun k => ENNReal.ofReal (C.p k) • Measure.dirac (C.z k))

theorem with_labels (hs : Standard μ) (hf : FewAtoms μ) :
    ∃ m : Fin (d*d+d+2+1), ∃ A : Cloud (Fin m.val) d, A.start = μ := by
  obtain ⟨s,hc,C,hC⟩ := hf.cloud hs.prob
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  exact ⟨⟨s.card,Nat.lt_succ_of_le hc⟩,relabel C e,(relabel_start C e).trans hC⟩

/-- A subsequence of any normalized sequence of small supports fits
one fixed label space. The size bound is the original quadrature bound. -/
theorem compact_labels {ρ : ℕ → Measure (Space d)}
    (hs : ∀ n, Standard (ρ n)) (hf : ∀ n, FewAtoms (ρ n)) :
    ∃ m : ℕ, m ≤ d*d+d+2 ∧ ∃ x : Point m d, Approachable x ∧
      ∃ (φ : ℕ → ℕ) (B : ℕ → Cloud (Fin m) d), Tendsto φ atTop atTop ∧
        (∀ n, (B n).start = ρ (φ n)) ∧ Tendsto (fun n => code (B n)) atTop (𝓝 x) := by
  have h : ∃ m : Fin (d*d+d+2+1), ∃ᶠ n in atTop, ∃ A : Cloud (Fin m.val) d, A.start = ρ n := by
    by_contra hn
    have hu : ∀ᶠ n in atTop, ∀ m : Fin (d*d+d+2+1), ¬ ∃ A : Cloud (Fin m.val) d,
        A.start = ρ n := by
      rw [eventually_all]
      exact fun k => not_frequently.mp (fun h' => hn ⟨k,h'⟩)
    obtain ⟨n,h₀⟩ := hu.exists
    obtain ⟨k,hk⟩ := with_labels (hs n) (hf n)
    exact h₀ k hk
  obtain ⟨k,hk⟩ := h
  obtain ⟨ψ,hψ,hc⟩ := exists_seq_forall_of_frequently hk
  choose B hB using hc
  have hb (n : ℕ) : Standard (B n).start := (hB n).symm ▸ hs _
  obtain ⟨x,_,φ,hφ,hx⟩ := valid_subsequence (u := fun n => code (B n))
    (fun n => code_valid (hb n))
  exact ⟨k.val,Nat.le_of_lt_succ k.isLt,x,⟨B ∘ φ,fun n => hb _,hx⟩,ψ ∘ φ,B ∘ φ,
    hψ.comp hφ.tendsto_atTop,fun n => hB (φ n),hx⟩

#print axioms compact_labels

end Peak

end
end Landau.Sharp
