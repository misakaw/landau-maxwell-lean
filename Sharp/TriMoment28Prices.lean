module
public import Sharp.TriMoment28StrictCol
public import Sharp.TriMoment28StrictMat
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Estimates

/-- Finite, exact versions of the ten estimates, with no mesh-dependent
correction on any right-hand side. -/
structure Prices (q : ℝ) (N : ℕ) : Prop where
  hot : costAt Ax.model Input.hot (fun z => 4*(scaleFactor z^2*lower z*upper z)) q N ≤ 2/5
  cold : costAt Side.model Input.cold (fun z => 4*(scaleFactor z^2*lower z*upper z)) q N ≤ 59/100
  angle : costAt Side.model Input.angle (fun z => 2*(lower z*upper z)) q N ≤ 5/3
  direct : costAt Side.model Input.direct (fun z => 1*(width z*scaleFactor z^2)) q N ≤ 89/1000
  fourth : costAt Side.model Input.fourth (fun z => 1*(width z^2)) q N ≤ 3/1
  gammaSq : costAt Cov.model Input.gammaSq (fun z => 32*((scaleFactor z*lower z*upper z)^2)) q N ≤ 69/100
  cross : costAt Cov.model Input.cross (fun z => 16*((scaleFactor z*lower z*upper z)^2)) q N ≤ 31/100
  diffSq : costAt Cov.model Input.diffSq (fun z => 32*((scaleFactor z*lower z*upper z)^2)) q N ≤ 63/100
  trace2 : costAt Cov.model Input.trace2 (fun z => 2*(lower z*upper z)) q N ≤ 7/4
  trace4 : costAt Cov.model Input.trace4 (fun z => 4*((lower z*upper z)^2)) q N ≤ 9/2

theorem Approach.prices {Q : ℕ → ℝ} {N : ℕ → ℕ} (H : Approach Q N q) :
    ∀ᶠ n in atTop, Prices (Q n) (N n) := by
  filter_upwards [H.hot_margin.eventually H.band.2,
    H.cold_margin.eventually H.band.2,
    H.angle_margin.eventually H.band.2,
    H.direct_margin.eventually H.band.2,
    H.fourth_margin.eventually H.band.2,
    H.gammaSq_margin.eventually H.band.2,
    H.cross_margin.eventually H.band.2,
    H.diffSq_margin.eventually H.band.2,
    H.trace2_margin.eventually H.band.2,
    H.trace4_margin.eventually H.band.2] with
    n hhot hcold hangle hdirect hfourth hgammaSq hcross hdiffSq htrace2 htrace4
  exact ⟨hhot,hcold,hangle,hdirect,hfourth,hgammaSq,hcross,hdiffSq,htrace2,htrace4⟩

theorem on_compact {K : Set ℝ} (hK : IsCompact K)
    (hb : K ⊆ Ico (76/77:ℝ) 1) :
    ∀ᶠ N : ℕ in atTop, ∀ q ∈ K, Prices q N := by
  by_contra h
  obtain ⟨N,hn,hu⟩ := exists_seq_forall_of_frequently (not_eventually.mp h)
  push Not at hu
  choose Q hQ hbad using hu
  obtain ⟨q,hq,φ,hφ,hl⟩ := hK.tendsto_subseq (x:=Q) hQ
  have ha : Approach (Q ∘ φ) (N ∘ φ) q := by
    refine ⟨hn.comp hφ.tendsto_atTop,Eventually.of_forall ?_,hl,hb hq⟩
    intro n
    have he := hb (hQ (φ n))
    exact ⟨by simp only [Function.comp_apply];linarith only [he.1],he.2.le⟩
  obtain ⟨n,he⟩ := ha.prices.exists
  exact hbad (φ n) he

theorem on_interval {b : ℝ} (hb : b < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ q ∈ Icc (76/77:ℝ) b, Prices q N :=
  on_compact isCompact_Icc fun _ hx => ⟨hx.1,hx.2.trans_lt hb⟩

end Estimates

#print axioms Estimates.on_interval

end
end Landau.Sharp.TriMoment
