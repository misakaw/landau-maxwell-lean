module
public import Sharp.SplitHeat29LineObjective
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace BeamModel
open Turn Two Landau.Velocity.Walk
variable {i j k : Fin d} {T : ℝ} {G : Profile} {p : Space d}

theorem simultaneous (hd : 2 ≤ d) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ s ∈ Ioc 0 T,
      objective d T s ≤ Leading.major (beta d) (s/T)+factor d/3 := by
  by_contra hh
  have hf : ∃ᶠ T in 𝓝[>] (0:ℝ), ∃ s ∈ Ioc 0 T,
      ¬ objective d T s ≤ Leading.major (beta d) (s/T)+factor d/3 := by
    simpa only [Filter.Frequently,not_exists,not_and,not_not] using hh
  obtain ⟨τ,hτ,hv⟩ := exists_seq_forall_of_frequently hf
  choose σ hσ hb using hv
  have ha (m : ℕ) : σ m / τ m ∈ Icc 0 1 := by
    have ht := lt_of_lt_of_le (hσ m).1 (hσ m).2
    exact ⟨div_nonneg (hσ m).1.le ht.le,(div_le_one ht).mpr (hσ m).2⟩
  obtain ⟨z,_,φ,hφ,hz⟩ :=
    isCompact_Icc.tendsto_subseq (x:=fun m => σ m/τ m) ha
  have hp : Pair (τ ∘ φ) (σ ∘ φ) z :=
    ⟨hτ.comp hφ.tendsto_atTop,fun m => hσ (φ m),hz⟩
  obtain ⟨m,hm⟩ := (hp.pay hd).exists
  exact hb (φ m) hm

theorem trial (hd : 3 ≤ d) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), Trial d (trialHeat T) T (hotWeight T) (coldWeight T)
      (allowance d T) := by
  have hd' : 2 ≤ d := by omega
  have hp := factor_pos hd'
  filter_upwards [simultaneous hd',allowance_cap hd,self_mem_nhdsWithin] with T hh hc ht
  have ht' : 0 < T := ht
  refine ⟨rfl,by simp [trialHeat],by simp [trialHeat],fun s _ => heat_axis T s,
    fun s _ => heat_side T s,top_trial hd' T,low_trial hd' T,
    ⟨by unfold hotWeight;positivity,by unfold coldWeight;positivity⟩,
    matchH T,matchC T,?_,?_,?_,hc⟩
  · simp [allowance,Leading.area]
  · exact fun s _ => (allowance' hd' ht' s).continuousAt.continuousWithinAt
  intro s hs
  refine ⟨_,allowance' hd' ht' s,?_⟩
  have he := hh s hs
  unfold objective at he
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_add,mul_div_cancel₀ _ hp.ne']
  linarith only [he]

#print axioms simultaneous
#print axioms trial

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
