module

public import NewBounds.Gap
public import NewBounds.HeatGap

@[expose] public section


namespace Landau.Velocity.Gap
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

open Landau.Dynamics Landau.High Landau.Velocity.Improved
variable {a b r s : ℝ} {U : Path d} {M : ℝ → Fin d → ℝ}




variable {c : ℝ}

def charge (C a c b R H : ℝ) : ℝ :=
  (1-Real.exp (-2*(b-c)))*(H^2/128)*(1-Real.exp (-2*(c-a))*R)^2/(2*C)

/-- The same penalty is kept as the denominator varies. -/
def Penalized (d : ℕ) (C : ℝ) : Prop :=
  ∀ {u : Space d → ℝ}, IsProbabilityMeasure (law u) → Regular u →
    (∑ i, temp u i = (d:ℝ)) →
    phi u (diffusion u) (order d) + 2*production u (diffusion u) (order d) +
      2*(production u (diffusion u) (order d))^2/C ≤ -imbalance (diffusion u)^2/128

theorem realized (hd : 2 ≤ d) : Penalized d (bound d) := by
  intro u h hr ht
  exact strengthened hd hr ht

theorem Penalized.forget {C : ℝ} (hP : Penalized d C) : Static d C := by
  intro u h hr ht
  exact (hP h hr ht).trans (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))

theorem general {C : ℝ} (hC : 0 < C) (hP : Penalized d C)
    (h : MomentFlow ν) (ha : 0 ≤ a) (hac : a ≤ c) (hcb : c ≤ b)
    (n : ℕ) {R : ℝ} (hR : R ≤ 1)
    (h₀ : ratio C (smoothedProduction (ν a) (regR n) (regS n)) ≤ R) :
    ratio C (smoothedProduction (ν b) (regR n) (regS n)) +
      charge C a c b R (imbalance (flowCoeff ν (regR n) (regS n) b)) ≤
      Real.exp (-2*(b-a))*R := by
  let M := flowCoeff ν (regR n) (regS n)
  let U := flowLog ν (regR n) (regS n)
  let L := Real.exp (-2*(c-a))*R
  have hs := rescaling_reg n
  have hn (x : ℝ) (hx : 0 ≤ x) : 0 ≤ along M U x := h.smoothed_nonneg hs hx
  have hx₀ := hn a ha
  have hRp : 0 ≤ R :=
    (show 0 ≤ ratio C (along M U a) from
      div_nonneg hx₀ (add_nonneg hC.le hx₀)).trans h₀
  have hl : L ≤ 1 := by
    have he := Real.exp_le_one_iff.mpr (show -2*(c-a) ≤ 0 by linarith)
    exact (mul_le_mul_of_nonneg_right he hRp).trans (by simpa using hR)
  have hu (x : ℝ) (hx : x ∈ Icc c b) : ratio C (along M U x) ≤ L := by
    have hav := hac.trans hx.1
    have hv := on_interval h hC ha hav (fun _ _ _ => fun hpr hr htt => hP.forget hpr hr htt) n
    have hv' := bounded hC hx₀ (hn x (ha.trans hav)) (sub_nonneg.mpr hav) hv
    refine hv'.trans (mul_le_mul ?_ h₀
      (div_nonneg hx₀ (add_nonneg hC.le hx₀)) (Real.exp_pos _).le)
    exact Real.exp_le_exp.mpr (by linarith [hx.1])
  have hf := h.smoothed (b := b) hs (ha.trans hac)
  have H := hf.sharper hcb
  have ho : ∀ᵐ x ∂volume.restrict (Icc c b), deriv (along M U) x + 2*along M U x +
      2*(along M U x)^2/C + imbalance (M b)^2/128 ≤ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,H.derivative,hf.regular_ae hcb] with x hx hdx hr
    refine le_trans (add_le_add_right (div_le_div_of_nonneg_right
      (smooth_decreases h hs ((ha.trans hac).trans hx.1) hx.2) (by norm_num : (0:ℝ) ≤ 128)) _)
      ?_
    change deriv (along M U) x + 2*along M U x +
      2*(along M U x)^2/C + imbalance (M x)^2/128 ≤ 0
    have hdv : deriv (along M U) x = rate M U x := hdx.1.deriv
    have hme : M x = diffusion (U x) := hf.diffusion_eq x hx
    rw [hdv,along,rate,hme]
    have hi := hP (hf.probability x hx) hr (hf.trace x hx)
    change phi (U x) (diffusion (U x)) (order d) + 2*production (U x) (diffusion (U x)) (order d) +
      2*production (U x) (diffusion (U x)) (order d)^2/C ≤ -imbalance (diffusion (U x))^2/128 at hi
    linarith only [hi]
  have hh := scalar hC hcb H.ac (fun x hx => hn x ((ha.trans hac).trans hx.1))
    hl (by positivity : 0 ≤ imbalance (M b)^2/128) hu ho
  refine hh.trans ((mul_le_mul_of_nonneg_left (hu c (left_mem_Icc.mpr hcb))
    (Real.exp_pos _).le).trans_eq ?_)
  dsimp only [L]
  rw [← mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem charged (h : MomentFlow ν) (ha : 0 ≤ a) (hac : a ≤ c) (hcb : c ≤ b)
    (n : ℕ) {R : ℝ} (hR : R ≤ 1)
    (h₀ : ratio (bound d) (smoothedProduction (ν a) (regR n) (regS n)) ≤ R) :
    ratio (bound d) (smoothedProduction (ν b) (regR n) (regS n)) +
      charge (bound d) a c b R (imbalance (flowCoeff ν (regR n) (regS n) b)) ≤
      Real.exp (-2*(b-a))*R :=
  general (positive h.dim) (realized h.dim) h ha hac hcb n hR h₀

end
end Landau.Velocity.Gap
