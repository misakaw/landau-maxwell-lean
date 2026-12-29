module
public import Sharp.Spin29ShiftedPropagate
public import Sharp.Spin29First
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

/-- Turn the cold half-interval rate budget into the angular Fisher bound.
The score and inverse-clock hypotheses are needed only after time `T/2`. -/
theorem angular_fisher_of_cold_half_budget {d : ℕ} {A : Scheme d} {ν : Curve d}
    {u : Space d → ℝ} [IsProbabilityMeasure (law u)] {i j : Fin d} {T : ℝ}
    {K₁ : ℝ → ℝ} {I : ℝ → Space d}
    (hT : 0 < T) (hT1 : T ≤ 1) (hνT : ν T = law u)
    (hValid : A.Valid T) (hLaw : Law A.M ν)
    (hProb : ∀ s, 0 ≤ s → IsProbabilityMeasure (ν s)) (hne : i ≠ j)
    (hAccount : Turn.Account A ν i j T K₁)
    (hScore : ∀ s ∈ Ioo (T/2) T, SplitHeat.ScoreBound (ν s) i (I s i))
    (hInv : ∀ s ∈ Ioo (T/2) T, ∀ k, 1/(A.p s k) ≤ A.M s k)
    {H Δ₀ C₀ Cᵢ CΔ : ℝ}
    (hH : 0 ≤ H) (hC₀ : 0 ≤ C₀) (hCᵢ : 0 ≤ Cᵢ)
    (hK₁ : ∀ s ∈ Ioo (T/2) T, K₁ s ≤ C₀*(H+Δ₀^2))
    (hI : ∀ s ∈ Ioo (T/2) T, I s i ≤ Cᵢ/s^2)
    (hM : ∀ s ∈ Ioo (T/2) T, 1/2 ≤ A.M s j)
    (hgap : ∀ s ∈ Ioo (T/2) T,
      (A.M s i-A.M s j)^2 ≤ CΔ^2*s^2*Δ₀^2)
    (hTail : Tails (law u)) (hDetect : Detect (law u)) (hu : TagFields u) :
    ∫ x, (rot i j u x)^2 ∂law u ≤
      2*(C₀+8*Cᵢ*CΔ^2)*(H+Δ₀^2)/T := by
  let c : ℝ := T/2
  let C : ℝ := C₀+8*Cᵢ*CΔ^2
  let V : ℝ := H+Δ₀^2
  let K₂ : ℝ → ℝ := fun t => C*V*(t-c)
  let K₂dot : ℝ → ℝ := fun _ => C*V
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have hcT : c < T := by dsimp [c]; linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hKpos : 0 ≤ K₂ T := by
    dsimp [K₂]
    have hgapT : 0 ≤ T-c := by dsimp [c]; linarith
    positivity
  have hKzero : K₂ c = 0 := by simp [K₂]
  have hKcont : ContinuousOn K₂ (Icc c T) := by
    dsimp [K₂]
    exact (continuousOn_id.sub continuousOn_const).const_mul (C*V)
  have hKderiv : ∀ s ∈ Ioo c T, HasDerivAt K₂ (K₂dot s) s := by
    intro s hs
    have hid : HasDerivAt (fun t : ℝ => t-c) 1 s := by
      simpa using (hasDerivAt_id s).sub_const c
    simpa [K₂,K₂dot,mul_comm,mul_left_comm,mul_assoc] using hid.const_mul (C*V)
  have hKrate : ∀ s ∈ Ioo c T,
      K₁ s + (4*(s-c)^2*(A.M s i-A.M s j)^2/(A.M s j))*I s i ≤ K₂dot s := by
    intro s hs
    have hbudget := Turn.cold_rate_budget_of_bounds (a:=c) (s:=s) (T:=T)
      (K₁:=K₁ s) (I:=I s i) (mi:=A.M s i) (mj:=A.M s j)
      (H:=H) (Δ₀:=Δ₀) (C₀:=C₀) (Cᵢ:=Cᵢ) (CΔ:=CΔ)
      hT hT1 (by rfl) hs.1.le hs.2.le (hK₁ s hs) hC₀ (hI s hs) hCᵢ
      (hM s hs) (hgap s hs) hH
    simpa [K₂dot,C,V,c,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hbudget
  have hmain := angular_fisher_of_shifted_transport (T:=T) (c:=c)
    hT hc hcT hνT hValid hLaw hProb hne hAccount hScore hInv
    K₂ K₂dot hKpos hKzero hKcont hKderiv hKrate hTail hDetect hu
  have hTne : T ≠ 0 := ne_of_gt hT
  have hresult : K₂ T/(T-c)^2 = 2*(C₀+8*Cᵢ*CΔ^2)*(H+Δ₀^2)/T := by
    dsimp [K₂,C,V,c]
    field_simp [hTne]
    ring
  simpa [hresult] using hmain

end Dual
end
end Landau.Sharp
