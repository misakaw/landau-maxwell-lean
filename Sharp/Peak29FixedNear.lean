module
public import Sharp.Peak29FixedCompact
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Peak

open Landau.Velocity.Atom

variable {m d : ℕ}

namespace Fixed
open Landau.Dynamics
variable {t a b c r δ : ℝ} {ν : Curve d} {x : Point m d}

open Landau.Sharp.Dual Landau.Sharp.Dual.SplitHeat
variable [NeZero d]

def Safe (d : ℕ) (a r : ℝ) (i : Fin d) : Prop :=
  ∀ t ∈ Icc a (1/5), ∀ ξ : Curve d, MomentFlow ξ → diffusivity (ξ 0) i ≤ r →
    ScaledD ξ t + scale t/50 ≤ (d:ℝ)+1

theorem sample (hd : 4 ≤ d) (ha : 0 < a) (E : Experiment d)
    {i : Fin d} (h : ¬Safe d a r i) :
    ∃ t ∈ Icc a (1/5), ∃ ρ : Measure (Space d), Standard ρ ∧ FewAtoms ρ ∧
      diffusivity ρ i ≤ r ∧ (d:ℝ)+1 < ScaledD (E.pathLaw ρ) t + scale t/50 := by
  unfold Safe at h
  push Not at h
  obtain ⟨t,ht,ξ,hv,he,hh⟩ := h
  have hp := ha.trans_le ht.1
  have hc : 0 ≤ (d:ℝ)+1-scale t/50 := by
    linarith only [Rectangle.one_fifth ht.2,Nat.cast_nonneg (α:=ℝ) d]
  obtain ⟨ρ,hs,hf,hg,hu⟩ :=
    atomic_violation E (by omega) hv hp hc (sub_lt_iff_lt_add.mpr hh)
  exact ⟨t,ht,ρ,hs,hf,by simpa only [diffusivity,hg] using he,sub_lt_iff_lt_add.mp hu⟩

theorem neighborhood (hd : 4 ≤ d) (ha : 0 < a) (i : Fin d) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Safe d a r i := by
  by_contra h
  have hf : ∃ᶠ r in 𝓝[>] (0:ℝ), ¬Safe d a r i := by simpa only [Filter.Frequently,not_not] using h
  obtain ⟨ε,hε,hv⟩ := exists_seq_forall_of_frequently hf
  obtain ⟨E,_,_,_⟩ := universal_realization (d:=d) (by omega)
  choose τ hτ ρ hs hA he hb using fun n => sample hd ha E (hv n)
  obtain ⟨t,ht,φ,hφ,hτ'⟩ := isCompact_Icc.tendsto_subseq hτ
  obtain ⟨m,_,x,_,ψ,A,hψ,hB,hx⟩ := compact_labels
    (ρ:=ρ ∘ φ) (fun n => hs (φ n)) (fun n => hA (φ n))
  have h' : Tendsto ε atTop (𝓝 0) := hε.mono_right nhdsWithin_le_nhds
  have hS : ∀ n, Standard (A n).start := fun n => (hB n).symm ▸ hs (φ (ψ n))
  refine limit_line (i:=i) hd E hS hx (hτ'.comp hψ) ⟨ha.trans_le ht.1,ht.2⟩
    ((h'.comp hφ.tendsto_atTop).comp hψ) ?_ ?_
  · intro n
    rw [hB]
    exact he (φ (ψ n))
  intro n
  rw [hB]
  exact hb (φ (ψ n))

#print axioms sample
#print axioms neighborhood

end Fixed
end Peak
end
end Landau.Sharp
