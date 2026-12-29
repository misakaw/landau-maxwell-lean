module
public import Sharp.SplitHeat29TangentFee
public import Sharp.SplitHeat29TangentSpread
public import Sharp.SplitHeat29TangentHot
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

namespace Tangent
open Turn Two Landau.Velocity.Walk BeamModel
variable {i j k : Fin d} {T δ : ℝ} {G : Profile} {p : Space d}

variable {τ σ ρ : ℕ → ℝ} {z y : ℝ}

/-- Increment per unit transverse diffusivity in the scalar rate. -/
def excess (d : ℕ) (T δ s : ℝ) :=
  hotP d T s*(hotCost d s (right d T s)+8*feeRate d T δ s) +
    order d*coldP d T s*coldExcess d T δ s + turns d T δ s

theorem Window.limit (h : Window τ σ ρ z y) (hd : 2 ≤ d) :
    Tendsto (fun m => τ m^2*excess d (τ m) (ρ m) (σ m)) atTop (𝓝 0) := by
  have ha := (h.toPair.r_lim hd).mul ((h.hotCost_lim hd).add ((h.fee_lim hd).const_mul 8))
  have hb := ((h.toPair.p_lim hd).const_mul (order d)).mul (h.coldExcess_lim hd)
  have hh := (ha.add hb).add (h.turns_lim hd)
  simp only [mul_zero,add_zero] at hh
  refine hh.congr' (Eventually.of_forall fun m => ?_)
  have ht := h.toPair.pos m
  simp only [excess,rS,pS,hotP,coldP]
  field_simp

/-- Uniform all the way down to zero transverse diffusivity, with no
restriction on its ratio to the square of the terminal time. -/
theorem uniform (hd : 2 ≤ d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ δ ∈ Icc 0 (2*T), ∀ s ∈ Ioc 0 T,
      excess d T δ s ≤ ε/T^2 := by
  by_contra hh
  have hf : ∃ᶠ T in 𝓝[>] (0:ℝ), ∃ δ ∈ Icc 0 (2*T), ∃ s ∈ Ioc 0 T,
      ¬ excess d T δ s ≤ ε/T^2 := by
    simpa only [Filter.Frequently,not_exists,not_and,not_not] using hh
  obtain ⟨τ,ht,hb⟩ := exists_seq_forall_of_frequently hf
  choose ρ hρ σ hσ hbad using hb
  have hp (m : ℕ) := lt_of_lt_of_le (hσ m).1 (hσ m).2
  have ha (m : ℕ) : (σ m/τ m,ρ m/τ m) ∈ (Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 2) :=
    ⟨⟨div_nonneg (hσ m).1.le (hp m).le,(div_le_one (hp m)).mpr (hσ m).2⟩,
      ⟨div_nonneg (hρ m).1 (hp m).le,(div_le_iff₀ (hp m)).mpr (hρ m).2⟩⟩
  obtain ⟨⟨z,y⟩,_,φ,hφ,hz⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
    (x:=fun m => (σ m/τ m,ρ m/τ m)) ha
  have hw : Window (τ ∘ φ) (σ ∘ φ) (ρ ∘ φ) z y :=
    ⟨⟨ht.comp hφ.tendsto_atTop,fun m => hσ (φ m),(continuous_fst.tendsto (z,y)).comp hz⟩,
      (continuous_snd.tendsto (z,y)).comp hz⟩
  obtain ⟨m,hm⟩ := ((hw.limit hd).eventually (gt_mem_nhds he)).exists
  exact hbad (φ m) ((le_div_iff₀ (sq_pos_of_pos (hp _))).mpr
    (by rw [mul_comm];exact (le_of_lt hm)))

#print axioms Window.limit
#print axioms uniform

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
