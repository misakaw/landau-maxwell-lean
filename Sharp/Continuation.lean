module
public import Sharp.Covariance
public import Sharp.Fisher

@[expose] public section
namespace Landau.Sharp
open Landau.Paper Landau.Paper.TwoBeamAudit Landau.Velocity
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Analytical inputs at one late time. The Fisher bounds and the differential
inequality before summing over temperatures are assumptions of the reduction. -/
def DirectionalInput (d : ℕ) (x g g' : ℝ) : Prop :=
  ∃ (t u β R B M L : ℝ) (T I : Fin d → ℝ),
    u = Real.exp (-2*t) ∧ x = 1-u ∧ β = 1/((d:ℝ)-1) ∧
    R = u^2 * Real.exp (-4*β*t) ∧ B = (u-R)/(1+2*β) ∧
    M = u^2*Real.exp (-2*β*t)*(1-Real.exp (-2*β*t))/β ∧
    L = (1-u+β*B-B+M)/((1-u-B)*(1-u+β*B)) ∧
    (∀ i, 0 ≤ T i) ∧ (∑ i, T i = d) ∧
    (∀ i, 1/(1-R+R*T i) ≤ I i) ∧ (∀ i, I i ≤ L) ∧
    g' ≤ (1+β)*β*Real.exp (-4*β*t)*x^2 * (∑ i, (3*T i-5/2)*I i)
      - (1/(d:ℝ)) * (g/x)^2

/-- Apply the scalar source estimate to G(x) = x (V(x) - d).
The barrier w may be greater than one to permit approximation at both endpoints. -/
theorem late_barrier {d : ℕ} (hd : 4 ≤ d) (G D : ℝ → ℝ) {x w : ℝ}
    (hx : 13/16 ≤ x) (hw : 1 ≤ w)
    (hc : ContinuousOn G (Icc (13/16) x))
    (hdiff : ∀ r ∈ Ioo (13/16) x, HasDerivAt G (D r) r)
    (hinput : ∀ r ∈ Ioo (13/16) x, DirectionalInput d r (G r) (D r))
    (hi : G (13/16) ≤ (13/16)*w) : G x ≤ x*w := by
  have hb : 0 ≤ 1/(d:ℝ) := by positivity
  have hstep (r : ℝ) (hr : r ∈ Ioo (13/16) x) :
      D r ≤ 1+1/(d:ℝ) - 1/(d:ℝ)*(G r/r)^2 := by
    obtain ⟨t,u,β,R,B,M,L,T,I,he,hx',hβ,hR,hB,hM,hL,hT,ht,hI,hI',hg⟩ := hinput r hr
    have hu : u ≤ 3/16 := by linarith [hr.1]
    have h := physical_source hd T I he hu hβ hR hB hM hL hT ht hI hI'
    rw [← hx'] at h
    linarith only [hg,h]
  have h := slab G D (by norm_num) hx (show 0 ≤ w by linarith) hb hc hdiff hi hstep
  have hn : 1+1/(d:ℝ)-w-1/(d:ℝ)*w^2 ≤ 0 := by
    have hs : 1 ≤ w^2 := by nlinarith
    nlinarith only [hw, mul_le_mul_of_nonneg_left hs hb]
  rwa [max_eq_right hn, mul_zero, add_zero] at h

/-- This is the remaining PDE input to late-time continuation. Approximating
trajectories need converge only at the two endpoints, and can be different
for every solution and final time. -/
def LateApproximation (d : ℕ) : Prop :=
  ∀ (f : ℝ → V d → ℝ), testData f → ∀ t : ℝ, 13/16 < scale t →
    ∃ (τ : ℝ) (G D : ℕ → ℝ → ℝ), 0 < τ ∧ scale τ = 13/16 ∧
      (∀ n, ContinuousOn (G n) (Icc (13/16) (scale t))) ∧
      (∀ n, ∀ r ∈ Ioo (13/16) (scale t), HasDerivAt (G n) (D n r) r) ∧
      (∀ n, ∀ r ∈ Ioo (13/16) (scale t), DirectionalInput d r (G n r) (D n r)) ∧
      Tendsto (fun n => G n (13/16) / (13/16)) atTop (𝓝 (value f τ - (d:ℝ))) ∧
      Tendsto (fun n => G n (scale t) / scale t) atTop (𝓝 (value f t - (d:ℝ)))

theorem restricted_iff {d : ℕ} (hd : 4 ≤ d) (h : LateApproximation d) :
    Twin.bestConstant d = (d:ℝ)+1 ↔
      ∀ (f : ℝ → V d → ℝ), testData f →
        ∀ t : ℝ, 0 < t → scale t ≤ 13/16 → value f t ≤ (d:ℝ)+1 := by
  rw [value_iff (by omega : 2 ≤ d)]
  refine ⟨fun hp f hf t ht _ => hp f hf t ht, ?_⟩
  intro hp f hf t ht
  rcases le_or_gt (scale t) (13/16) with hs|hs
  · exact hp f hf t ht hs
  obtain ⟨τ,G,D,hτ,hτ',hc,hdiff,hinput,hleft,hright⟩ := h f hf t hs
  have hτ0 : value f τ - (d:ℝ) ≤ 1 := by linarith only [hp f hf τ hτ hτ'.le]
  have hcomp (n : ℕ) :
      G n (scale t)/scale t ≤ max 1 (G n (13/16)/(13/16)) := by
    rw [div_le_iff₀ (scale_range ht).1, mul_comm]
    apply late_barrier hd _ (D n) hs.le (le_max_left _ _) (hc n) (hdiff n) (hinput n)
    rw [mul_comm, ← div_le_iff₀ (by norm_num : (0:ℝ) < 13/16)]
    exact le_max_right _ _
  have hle : value f t - (d:ℝ) ≤ max 1 (value f τ - (d:ℝ)) :=
    le_of_tendsto_of_tendsto' hright (tendsto_const_nhds.max hleft) hcomp
  rw [max_eq_left hτ0] at hle
  linarith

#print axioms late_barrier
#print axioms restricted_iff
end Landau.Sharp
