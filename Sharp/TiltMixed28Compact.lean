module
public import Sharp.TiltMixed28MeanValue
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace TiltMixed

open Landau.Dynamics Landau.Velocity.Atom

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}


variable {x y J : ℝ} {F G K : ℕ → ℝ → ℝ → ℝ}

def Above (q : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, q n ≤ L+ε

theorem Above.limit {q : ℕ → ℝ} {L L' : ℝ} (hu : Above q L) (hq : Tendsto q atTop (𝓝 L')) :
    L' ≤ L := by
  by_contra! h
  linarith only [h,le_of_tendsto hq (hu ((L'-L)/2) (by linarith))]

theorem Above.sub_limit {q r : ℕ → ℝ} {L R : ℝ} (hu : Above q L) (hr : Tendsto r atTop (𝓝 R)) :
    Above (fun n => q n-r n) (L-R) := by
  intro ε hε
  filter_upwards [hu _ (half_pos hε),hr.eventually (lt_mem_nhds (show R-ε/2 < R by linarith))]
    with n hq hn
  linarith only [hq,show R-ε/2 < r n from hn]

def AtPoints (K : ℕ → ℝ → ℝ → ℝ) (a x b y : ℝ) : Prop :=
  ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ (u v : ℕ → ℝ) (r s : ℝ),
    (∀ n, u n ∈ Ioo a x) → (∀ n, v n ∈ Ioo b 1) →
    r ∈ Icc a x → s ∈ Icc b 1 → Tendsto u atTop (𝓝 r) → Tendsto v atTop (𝓝 s) →
    Above (fun n => K (φ n) (u n) (v n)) (rate r*Real.sqrt y)

/-- Compactness is used for the two mean-value points, without any
convergence assumption for derivatives at time zero. -/
theorem pass (hx : a < x) (hb : b < 1)
    (hd : ∀ n, Derivatives (F n) (G n) (K n) a x b)
    (hl : Tendsto (fun n => increment (F n) a x b) atTop (𝓝 J))
    (hu : AtPoints K a x b y) : J ≤ charge a x y b := by
  choose u hu' v hv he using fun n => witness hx hb (hd n) y
  obtain ⟨r,hr,φ,hφ,h₁⟩ := isCompact_Icc.tendsto_subseq (x:=u)
    (fun n => Ioo_subset_Icc_self (hu' n))
  obtain ⟨s,hs,ψ,hψ,h₂⟩ := isCompact_Icc.tendsto_subseq (x:=v ∘ φ)
    (fun n => Ioo_subset_Icc_self (hv (φ n)))
  let χ := φ ∘ ψ
  have hχ : Tendsto χ atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have h₃ : Tendsto (u ∘ χ) atTop (𝓝 r) := h₁.comp hψ.tendsto_atTop
  have hi := hu χ hχ (u ∘ χ) (v ∘ χ) r s (fun n => hu' _) (fun n => hv _) hr hs h₃ h₂
  have hj : Tendsto (fun n => rate ((u ∘ χ) n)*Real.sqrt y) atTop (𝓝 (rate r*Real.sqrt y)) :=
    ((show Continuous (fun s => rate s*Real.sqrt y) by unfold rate;fun_prop).tendsto r).comp h₃
  have hd' : 0 < (x-a)*(1-b) := mul_pos (sub_pos.mpr hx) (sub_pos.mpr hb)
  have hf : Tendsto (fun n => K (χ n) ((u ∘ χ) n) ((v ∘ χ) n) -
      rate ((u ∘ χ) n)*Real.sqrt y) atTop (𝓝 ((J-charge a x y b)/((x-a)*(1-b)))) := by
    refine (((hl.comp hχ).sub_const (charge a x y b)).div_const ((x-a)*(1-b))).congr' ?_
    filter_upwards with n
    simp only [Function.comp_apply,he,mul_div_cancel_right₀ _ hd'.ne']
  have hm := (hi.sub_limit hj).limit hf
  rw [sub_self,div_le_iff₀ hd',zero_mul] at hm
  exact sub_nonpos.mp hm

#print axioms pass

end TiltMixed

end
end Landau.Sharp
