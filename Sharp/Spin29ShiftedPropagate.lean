module
public import Sharp.Spin29RunningShifted
public import Sharp.Spin29EndpointDual
public import Sharp.Poly28Motion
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

theorem angular_fisher_of_shifted_transport {d : ℕ} {A : Scheme d} {ν : Curve d}
    {u : Space d → ℝ} [IsProbabilityMeasure (law u)] {i j : Fin d} {T c : ℝ}
    {K₁ : ℝ → ℝ} {I : ℝ → Space d}
    (_hT : 0 < T) (hc : 0 ≤ c) (hcT : c < T) (hνT : ν T = law u)
    (hValid : A.Valid T) (hLaw : Law A.M ν)
    (hProb : ∀ s, 0 ≤ s → IsProbabilityMeasure (ν s)) (hne : i ≠ j)
    (hAccount : Turn.Account A ν i j T K₁)
    (hScore : ∀ s ∈ Ioo c T, SplitHeat.ScoreBound (ν s) i (I s i))
    (hInv : ∀ s ∈ Ioo c T, ∀ k, 1/(A.p s k) ≤ A.M s k)
    (K₂ K₂dot : ℝ → ℝ) (hKpos : 0 ≤ K₂ T) (hKzero : K₂ c = 0)
    (hKcont : ContinuousOn K₂ (Icc c T))
    (hKderiv : ∀ s ∈ Ioo c T, HasDerivAt K₂ (K₂dot s) s)
    (hKrate : ∀ s ∈ Ioo c T,
      K₁ s + (4*(s-c)^2*(A.M s i-A.M s j)^2/(A.M s j))*I s i ≤ K₂dot s)
    (hTail : Tails (law u)) (hDetect : Detect (law u)) (hu : TagFields u) :
    ∫ x, (rot i j u x)^2 ∂law u ≤ K₂ T/(T-c)^2 := by
  apply angular_fisher_of_polynomial_closure hTail hDetect hu
  intro n f hf
  let N := max 2 n
  have hn : 2 ≤ N := le_max_left _ _
  have hpoly : Poly N f := hf.mono (le_max_right _ _)
  let L := T-c
  let Q : ℝ → Trial d N := source hn (fun _ => 0)
  have hQ : ∀ B : Module.Basis (Fin (Module.finrank ℝ (Trial d N))) ℝ (Trial d N),
      ContinuousOn (fun t => B.equivFun (Q t)) (Icc 0 T) := by
    intro B
    exact source_cont hn (fun _ => continuousOn_const) B
  let P : ℝ → (Unit → Scalar d) → Prop := fun t g =>
    ∀ r : ℝ, 0 ≤ (∫ x, (g () x)^2 ∂ν t) -
      2*r*(t-c)*(∫ x, rot i j (g ()) x ∂ν t) + r^2*K₂ t
  have hInit : ∀ g, (∀ q, Poly N (g q)) → P c g := by
    intro g hg r
    have hsquare : 0 ≤ ∫ x, (g () x)^2 ∂ν c := integral_nonneg fun x => sq_nonneg _
    simpa [P,hKzero] using hsquare
  have hStep : ∀ a b, c ≤ a → a ≤ b → b ≤ T →
      ∀ F : Unit → ℝ → Scalar d, (∀ q, Running A.M a b Q (F q)) →
        P a (fun q => F q a) → P b (fun q => F q b) := by
    intro a b hca' hab hbt F hF hstart r
    have ha : 0 ≤ a := hc.trans hca'
    have hlocal := running_second_transport_shifted (c:=c) hc hca' ha hab hbt
      hValid hLaw hProb hne hAccount hn (hF ()) hScore hInv
      (hKcont.mono (Icc_subset_Icc hca' hbt))
      (fun s hs => hKderiv s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      hKrate r
    have hleft := hstart r
    simpa [P,spinEnergy,spinRotation] using hleft.trans hlocal
  obtain ⟨δ,hδ,H⟩ := backward_segment Q hQ hValid.continuous_M
  have hglobal' : ∀ g, (∀ q, Poly N (g q)) → P (c+L) g := by
    apply segment_induction (by dsimp [L]; linarith) hδ
      (fun t => ∀ g, (∀ q, Poly N (g q)) → P (c+t) g)
    · intro g hg
      simpa using hInit g hg
    · intro a b ha hab hb hsmall hprev g hg
      let aa := c+a
      let bb := c+b
      have haa : c ≤ aa := by dsimp [aa]; linarith
      have hab' : aa ≤ bb := by dsimp [aa,bb]; linarith
      have hbb : bb ≤ T := by dsimp [bb,L] at hb; linarith
      choose F he hF using fun q => H aa bb (by dsimp [aa]; linarith) hab' hbb
        (by dsimp [aa,bb]; linarith [hsmall]) (g q) (hg q)
      have hstart := hprev (fun q => F q aa) (fun q => (hF q).1 aa)
      have hs := hStep aa bb haa hab' hbb F hF hstart
      have heq : (fun q => F q bb) = g := funext he
      simpa [aa,bb] using heq ▸ hs
  have hglobal : ∀ g, (∀ q, Poly N (g q)) → P T g := by
    simpa [L] using hglobal'
  have hquad : ∀ r : ℝ, 0 ≤ (∫ x, f x^2 ∂law u) -
      2*r*(T-c)*(∫ x, rot i j f x ∂law u) + r^2*K₂ T := by
    intro r
    have hh := hglobal (fun _ : Unit => f) (fun _ => hpoly) r
    simpa [P,hνT] using hh
  have hlag : 0 < T-c := by linarith
  have hweak := endpoint_weak_dual hlag hKpos hquad
  have hlag2 : 0 < (T-c)^2 := sq_pos_of_pos hlag
  have hdiv := div_le_div_of_nonneg_right hweak hlag2.le
  field_simp [ne_of_gt hlag2] at hdiv ⊢
  nlinarith [hdiv]

end Dual
end
end Landau.Sharp
