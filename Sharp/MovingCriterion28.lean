module
public import Sharp.MovingExtract28
public import Sharp.MovingEnergy28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Moving

open Landau.Velocity.Atom

variable {j i k : Fin d} {v w : Space d}


open Landau.Dynamics

variable [NeZero d] {E : Experiment d}

/-- Averaged second moments, with no per-label bound. -/
def MomentBound (d : ℕ) [NeZero d] : Prop :=
  ∀ {I : ℕ → Type} [∀ n, Fintype (I n)] {A : ∀ n, Cloud (I n) d} {τ : ℕ → ℝ}
    {c : ℝ} {j : Fin d}, (∀ n, Standard (A n).start) → Tendsto τ atTop (𝓝[>] 0) →
    Tendsto (fun n => diffusivity (A n).start j / τ n) atTop (𝓝 c) →
      ∃ M : ℝ, ∀ᶠ n in atTop, (∑ k, (A n).p k * size (component (A n) j k (τ n))) ≤ M

def MixtureBound (E : Experiment d) : Prop :=
  ∀ {ι : Type} [Fintype ι] {A : Cloud ι d} {a b : ℝ}, Standard A.start → 0 < a → a < b →
    entropyAt (E.pathLaw A.start) a - entropyAt (E.pathLaw A.start) b ≤
      ∑ k, A.p k * (entropyAt (tagFlow A k) a - entropyAt (tagFlow A k) b)

variable {I : ℕ → Type} [∀ n, Fintype (I n)] {A : ∀ n, Cloud (I n) d}
    {τ : ℕ → ℝ} {ρ : ℕ → Measure (Space d)} {c C θ : ℝ}

theorem average_energy (hd : 2 ≤ d) (hB : MomentBound d)
    (hs : ∀ n, Standard (A n).start) (ht : Tendsto τ atTop (𝓝[>] 0))
    (hc : Tendsto (fun n => diffusivity (A n).start j / τ n) atTop (𝓝 c))
    (hθ : 0 < θ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, (∑ k, (A n).p k * penalty (A n) j θ (τ n) k) ≤ M := by
  obtain ⟨L,hL⟩ := hB (A := A) hs ht hc
  obtain ⟨K,hK⟩ := hB (A := A) hs (time_mul hθ ht) (ratio_mul θ hc)
  let M := (d:ℝ) + order d * (c+1) + K + L
  refine ⟨max 1 M,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  filter_upwards [hL,hK,ht.eventually self_mem_nhdsWithin,
    hc.eventually (gt_mem_nhds (lt_add_one c))] with n hn hn' hp hc'
  apply le_trans _ (le_max_right _ _)
  simp only [penalty,mul_add,Finset.sum_add_distrib]
  exact add_le_add (add_le_add
    (Cloud.moving_label_r2_le (A n) j hp hd (hs n) (le_of_lt hc')) hn') hn

theorem mixture_excess {ι : Type} [Fintype ι] (h : MixtureBound E)
    {D : Cloud ι d} (hs : Standard D.start) (ht : 0 < t) (hθ : θ ∈ Ioo (0:ℝ) 1) :
    excess (E.pathLaw D.start) θ t ≤ ∑ k, D.p k * excess (tagFlow D k) θ t := by
  have hl := h (A := D) hs (mul_pos hθ.1 ht) (mul_lt_of_lt_one_left ht hθ.2)
  unfold excess
  conv_rhs =>
    enter [2,k]
    rw [mul_sub]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,D.total,one_mul]
  exact sub_le_sub hl le_rfl

/-- Contraposition at the original supremum. A strictly positive uniform
excess produces a strictly positive change of entropy for the limiting
affine law at one finite label. -/
theorem tangent_violation (hd : 2 ≤ d) (hB : MomentBound d) (hD : MixtureBound E)
    (hC : (d:ℝ)+1 < C) (w : Small.Witness E j C c τ ρ) :
    ∃ θ ∈ Ioo (0:ℝ) 1, ∃ v, 0 < increment j c θ v := by
  obtain ⟨θ,hθ,ε,hε,hx⟩ := drop_of_witness hd hC w
  have hcloud := fun n => (w.few n).cloud (w.standard n).prob
  choose S _ A hA using hcloud
  have hs : ∀ n, Standard (A n).start := by
    intro n
    rw [hA n]
    exact w.standard n
  have hm : ∀ n, MinDiffusion (A n).start (diffusivity (A n).start j) := by
    intro n
    rw [hA n]
    exact w.minimum n
  have hr : Tendsto (fun n => diffusivity (A n).start j / τ n) atTop (𝓝 c) := by
    simp_rw [hA]
    exact w.ratio
  obtain ⟨M,hM,hen⟩ := average_energy (A := A) hd hB hs w.times hr hθ.1
  refine ⟨θ,hθ,extract_increment (A := A) hd hs hm w.times hr hθ.1 hε hM hen ?_⟩
  filter_upwards [hx] with n hn
  have hu := mixture_excess hD (hs n) (w.positive n) hθ
  rw [hA n] at hu
  exact hn.trans_le hu

theorem sharp_of_order (hd : 2 ≤ d) (hB : MomentBound d) (hD : MixtureBound E)
    (ho : TangentOrder d) :
    Tendsto (scaledSupremum d) (𝓝[>] (0:ℝ)) (𝓝 ((d:ℝ)+1)) := by
  refine (Small.short_limit_iff E hd).mpr ?_
  rintro ⟨i,C,c,τ,ρ,hC,hc,hr,_,w⟩
  obtain ⟨θ,hθ,v,hv⟩ := tangent_violation hd hB hD hC w
  exact hv.not_ge (ho i c hc hr θ hθ v)

#print axioms tangent_violation
#print axioms sharp_of_order

end Moving

end
end Landau.Sharp
