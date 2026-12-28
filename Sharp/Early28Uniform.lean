module
public import Sharp.Early28Upper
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

namespace Early
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T : ℝ}

variable {ρ : ℕ → Measure (Space 3)} {τ σ : ℕ → ℝ}

/-- The endpoint time does not determine the size of an interior
time relative to the diffusivity. This hypothesis on asymptotic
formulas includes limiting ratios equal to zero. -/
def Expansion : Prop :=
  ∀ (ρ : ℕ → Measure (Space 3)) (k : Fin 3) (τ : ℕ → ℝ),
    Narrow ρ k τ → Refined ρ k τ

theorem Narrow.comp (h : Narrow ρ k τ) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Narrow (ρ ∘ φ) k (τ ∘ φ) :=
  ⟨fun n => h.standard (φ n),fun n => h.pos (φ n),h.time.comp hφ,h.thin.comp hφ⟩

theorem simultaneous (H : Expansion) (h : Narrow ρ k τ) :
    ∀ᶠ n in atTop, ∀ s ∈ Ioc 0 (τ n), Fits k (τ n) s (due (ρ n) k s) := by
  by_contra hh
  have hf : ∃ᶠ n in atTop, ∃ s ∈ Ioc 0 (τ n), ¬ Fits k (τ n) s (due (ρ n) k s) := by
    simpa only [Filter.Frequently,not_exists,not_and,not_not] using hh
  obtain ⟨φ,hφ,hv⟩ := exists_seq_forall_of_frequently hf
  choose S hS hb using hv
  have ha (n : ℕ) : S n / τ (φ n) ∈ Icc 0 1 :=
    ⟨div_nonneg (hS n).1.le (h.pos _).le,
      (div_le_iff₀ (h.pos _)).mpr (by rw [one_mul];exact (hS n).2)⟩
  obtain ⟨a,_,ψ,hψ,hl⟩ :=
    isCompact_Icc.tendsto_subseq (x:=fun n => S n/τ (φ n)) ha
  have hn := h.comp (hφ.comp hψ.tendsto_atTop)
  have hu : Slice (τ ∘ (φ ∘ ψ)) (S ∘ ψ) a := ⟨fun n => hS (ψ n),hl⟩
  obtain ⟨n,he⟩ := (fits hn hu (H _ _ _ hn _ _ hu)).exists
  exact hb (ψ n) he

#print axioms simultaneous

end Early

end Dual

end
end Landau.Sharp
