module
public import Sharp.Spin29ShiftedPropagate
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

theorem cold_split_rate_budget {s c K₁ I mi mj H G C₀ Cs Cᵢ Cg : ℝ}
    (hc : 0 ≤ c) (hcs : c ≤ s) (hs : 0 < s)
    (hK₁ : K₁ ≤ C₀*H+Cs*G) (_hC₀ : 0 ≤ C₀) (_hCs : 0 ≤ Cs)
    (hI : I ≤ Cᵢ/s^2) (hI0 : 0 ≤ I) (hCᵢ : 0 ≤ Cᵢ)
    (hM : 1/2 ≤ mj) (hgap : (mi-mj)^2 ≤ Cg*G)
    (hCg : 0 ≤ Cg) (_hH : 0 ≤ H) (hG : 0 ≤ G) :
    K₁+4*(s-c)^2*(mi-mj)^2*I/mj ≤ C₀*H+(Cs+8*Cᵢ*Cg)*G := by
  have hmpos : 0 < mj := by linarith
  have hinv : 1/mj ≤ 2 := by
    apply (div_le_iff₀ hmpos).2
    nlinarith
  have hsc : 0 ≤ s-c := sub_nonneg.mpr hcs
  have hscle : s-c ≤ s := by linarith [hc]
  have hIpos : 0 ≤ I := hI0
  have hs2 : 0 < s^2 := sq_pos_of_pos hs
  have hscaledI : s^2*I ≤ Cᵢ := by
    have hh := mul_le_mul_of_nonneg_left hI (sq_nonneg s)
    have he : s^2*(Cᵢ/s^2) = Cᵢ := by field_simp [ne_of_gt hs2]
    rw [he] at hh
    exact hh
  have hratio : (s-c)^2/s^2 ≤ 1 := by
    apply (div_le_iff₀ hs2).2
    nlinarith [hscle]
  have hnoise : 4*(s-c)^2*(mi-mj)^2*I/mj ≤ 8*Cᵢ*Cg*G := by
    have hratio4 : 0 ≤ 4*(s-c)^2/s^2 := by positivity
    have hratio4le : 4*(s-c)^2/s^2 ≤ 4 := by
      calc
        4*(s-c)^2/s^2 = 4*((s-c)^2/s^2) := by ring
        _ ≤ 4*1 := mul_le_mul_of_nonneg_left hratio (by norm_num)
        _ = 4 := by ring
    have hinvpos : 0 ≤ 1/mj := (one_div_pos.mpr hmpos).le
    have htermEq :
        4*(s-c)^2*(mi-mj)^2*I/mj =
          (4*(s-c)^2/s^2)*(s^2*I)*(mi-mj)^2*(1/mj) := by
      field_simp [ne_of_gt hs2,ne_of_gt hmpos]
    rw [htermEq]
    have hb0 : 0 ≤ s^2*I := mul_nonneg (sq_nonneg s) hIpos
    have hg0 : 0 ≤ (mi-mj)^2 := sq_nonneg _
    have hcgG0 : 0 ≤ Cg*G := mul_nonneg hCg hG
    calc
      (4*(s-c)^2/s^2)*(s^2*I)*(mi-mj)^2*(1/mj) ≤
          4*(s^2*I)*(mi-mj)^2*(1/mj) := by
        gcongr
      _ ≤ 4*Cᵢ*(mi-mj)^2*(1/mj) := by
        gcongr
      _ ≤ 4*Cᵢ*(Cg*G)*(1/mj) := by
        gcongr
      _ ≤ 4*Cᵢ*(Cg*G)*2 := by
        gcongr
      _ = 8*Cᵢ*Cg*G := by ring
  linarith [hK₁,hnoise]

theorem angular_fisher_of_cold_split_budget {d : ℕ} {A : Scheme d} {ν : Curve d}
    {u : Space d → ℝ} [IsProbabilityMeasure (law u)] {i j : Fin d} {T : ℝ}
    {K₁ : ℝ → ℝ} {I : ℝ → Space d}
    (hT : 0 < T) (_hT1 : T ≤ 1) (hνT : ν T = law u)
    (hValid : A.Valid T) (hLaw : Law A.M ν)
    (hProb : ∀ s, 0 ≤ s → IsProbabilityMeasure (ν s)) (hne : i ≠ j)
    (hAccount : Turn.Account A ν i j T K₁)
    (hScore : ∀ s ∈ Ioo (T/2) T, SplitHeat.ScoreBound (ν s) i (I s i))
    (hInv : ∀ s ∈ Ioo (T/2) T, ∀ k, 1/(A.p s k) ≤ A.M s k)
    {H G C₀ Cs Cᵢ Cg : ℝ}
    (hH : 0 ≤ H) (hG : 0 ≤ G) (hC₀ : 0 ≤ C₀) (hCs : 0 ≤ Cs)
    (hCᵢ : 0 ≤ Cᵢ) (hCg : 0 ≤ Cg)
    (hK₁ : ∀ s ∈ Ioo (T/2) T, K₁ s ≤ C₀*H+Cs*G)
    (hI : ∀ s ∈ Ioo (T/2) T, I s i ≤ Cᵢ/s^2)
    (hI0 : ∀ s ∈ Ioo (T/2) T, 0 ≤ I s i)
    (hM : ∀ s ∈ Ioo (T/2) T, 1/2 ≤ A.M s j)
    (hgap : ∀ s ∈ Ioo (T/2) T, (A.M s i-A.M s j)^2 ≤ Cg*G)
    (hTail : Tails (law u)) (hDetect : Detect (law u)) (hu : TagFields u) :
    ∫ x, (rot i j u x)^2 ∂law u ≤ 2*(C₀*H+(Cs+8*Cᵢ*Cg)*G)/T := by
  let c : ℝ := T/2
  let V : ℝ := C₀*H+(Cs+8*Cᵢ*Cg)*G
  let K₂ : ℝ → ℝ := fun t => V*(t-c)
  let K₂dot : ℝ → ℝ := fun _ => V
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have hcT : c < T := by dsimp [c]; linarith
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hKpos : 0 ≤ K₂ T := by
    dsimp [K₂]
    have hgapT : 0 ≤ T-c := by dsimp [c]; linarith
    positivity
  have hKzero : K₂ c = 0 := by simp [K₂]
  have hKcont : ContinuousOn K₂ (Icc c T) := by
    dsimp [K₂]
    exact (continuousOn_id.sub continuousOn_const).const_mul V
  have hKderiv : ∀ s ∈ Ioo c T, HasDerivAt K₂ (K₂dot s) s := by
    intro s hs
    have hid : HasDerivAt (fun t : ℝ => t-c) 1 s := by
      simpa using (hasDerivAt_id s).sub_const c
    simpa [K₂,K₂dot] using hid.const_mul V
  have hKrate : ∀ s ∈ Ioo c T,
      K₁ s+(4*(s-c)^2*(A.M s i-A.M s j)^2/(A.M s j))*I s i ≤ K₂dot s := by
    intro s hs
    have hrate := cold_split_rate_budget (s:=s) (c:=c) (K₁:=K₁ s) (I:=I s i)
      (mi:=A.M s i) (mj:=A.M s j) (H:=H) (G:=G) (C₀:=C₀) (Cs:=Cs) (Cᵢ:=Cᵢ) (Cg:=Cg)
      hc hs.1.le (by linarith [hc,hs.1]) (hK₁ s hs) hC₀ hCs
      (hI s hs) (hI0 s hs) hCᵢ (hM s hs) (hgap s hs) hCg hH hG
    simpa [K₂dot,V,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hrate
  have hmain := angular_fisher_of_shifted_transport (T:=T) (c:=c)
    hT hc hcT hνT hValid hLaw hProb hne hAccount hScore hInv
    K₂ K₂dot hKpos hKzero hKcont hKderiv hKrate hTail hDetect hu
  have hTne : T ≠ 0 := ne_of_gt hT
  have hresult : K₂ T/(T-c)^2 = 2*V/T := by
    dsimp [K₂,c]
    field_simp [hTne]
    ring
  simpa [hresult,V] using hmain

end Dual
end
end Landau.Sharp
