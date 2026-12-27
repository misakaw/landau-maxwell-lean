module
public import Landau.WalkContinuous
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


def clockEuler (L D : ℝ) (g : ℝ → ℝ) (m u : ℝ) (k : ℕ) :=
  (1-L*m+D*m^2)*u + m*g (k*m)

private theorem clock_error {F : ℕ → ℝ} {L D m ε : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (g x-L*f x) x)
    (hz : F 0 = f 0) (hs : ∀ k, F (k+1) = clockEuler L D g m (F k) k)
    (hm : 0 < m) (ha : |1-L*m+D*m^2| ≤ 1)
    (hsmall : ∀ x ∈ Icc (0:ℝ) 1, |m*(D*f x)| ≤ ε/4)
    (hclose : ∀ x ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, x < v → v < x+m →
      |(g x-L*f x) - (g v-L*f v)| < ε/4) (k : ℕ) (hk : (k:ℝ)*m ≤ 1) :
    |F k - f (k*m)| ≤ (k:ℝ)*m*(ε/2) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  induction k with
  | zero => simp [hz]
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hk ⊢
    have hx : (k:ℝ)*m ∈ Icc (0:ℝ) 1 := ⟨by positivity,by linarith⟩
    obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope f (fun v => g v-L*f v)
      (show (k:ℝ)*m < (k:ℝ)*m+m by linarith) hc.continuousOn (fun z _ => hf z)
    rw [add_sub_cancel_left] at he
    have hv' : v ∈ Icc (0:ℝ) 1 := ⟨hx.1.trans hv.1.le,hv.2.le.trans hk⟩
    have hd := hclose _ hx _ hv' hv.1 hv.2
    have id : F (k+1) - f (k*m+m) =
        (1-L*m+D*m^2)*(F k-f (k*m)) +
          m*((g (k*m)-L*f (k*m)-(g v-L*f v)) + m*(D*f (k*m))) := by
      rw [hs,clockEuler]
      linarith only [(eq_div_iff hm.ne').mp he]
    rw [id]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul m,abs_of_pos hm]
    refine (add_le_add
      ((mul_le_of_le_one_left (abs_nonneg _) ha).trans (ih hx.2))
      (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hd.le (hsmall _ hx)))
        hm.le)).trans ?_
    exact le_of_eq (by ring)

/-- Convergence of the scalar two-clock Euler recursion. The quadratic
mesh correction is the product of the two drift increments. -/
theorem clockEuler_limit {F : ℕ → ℕ → ℝ} {L D : ℝ} {f g : ℝ → ℝ}
    (hL : 0 < L) (hg : Continuous g)
    (hf : ∀ x, HasDerivAt f (g x-L*f x) x)
    (hz : ∀ n, F n 0 = f 0)
    (hs : ∀ n k, F n (k+1) = clockEuler L D g (mesh 1 n) (F n k) k) :
    Tendsto (fun n => F n (n+1)) refineNat (𝓝 (f 1)) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  have hb : Continuous (fun x => D*f x) := continuous_const.mul hc
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hb.continuousOn
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : Continuous (fun x => g x-L*f x) := hg.sub (continuous_const.mul hc)
  have hu := (isCompact_Icc (a := (0:ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    hp.continuousOn
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/4) (by positivity)
  have hm := mesh_limit (1:ℝ)
  have hh : Tendsto (fun n => L-D*mesh 1 n) refineNat (𝓝 L) := by
    simpa using (hm.const_mul D).const_sub L
  have hsmall : Tendsto (fun n => (L-D*mesh 1 n)*mesh 1 n) refineNat (𝓝 0) := by
    simpa using hh.mul hm
  have hcost : Tendsto (fun n => mesh 1 n*C) refineNat (𝓝 0) := by
    simpa using hm.mul_const C
  filter_upwards [hm.eventually (gt_mem_nhds hδ),hh.eventually (lt_mem_nhds hL),
    hsmall.eventually (gt_mem_nhds zero_lt_one),
    hcost.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))] with n h₁ h₂ h₃ h₄
  have hm₀ : 0 < mesh 1 n := mesh_pos zero_lt_one n
  have hA : |1-L*mesh 1 n+D*(mesh 1 n)^2| ≤ 1 := by
    have ha : 0 ≤ (L-D*mesh 1 n)*mesh 1 n := mul_nonneg h₂.le hm₀.le
    apply abs_le.mpr
    constructor <;> linarith only [ha,h₃]
  have hl := clock_error (ε := ε) hf (hz n) (hs n) hm₀ hA (fun x hx => by
      rw [abs_mul,abs_of_pos hm₀,← Real.norm_eq_abs (D * _)]
      exact (mul_le_mul_of_nonneg_left (hC _ hx) hm₀.le).trans h₄.le)
    (fun x hx v hv hlt hgt => by
      have hd : dist x v < δ := by rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hlt)]; linarith
      simpa only [Real.dist_eq] using hclose x hx v hv hd) (n+1) (mesh_exact n).le
  rw [mesh_exact,one_mul] at hl
  rw [Real.dist_eq]
  exact hl.trans_lt (half_lt_self hε)

#print axioms clockEuler_limit

end
end Landau.Sharp
