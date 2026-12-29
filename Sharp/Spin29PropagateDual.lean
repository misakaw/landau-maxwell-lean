module
public import Sharp.Spin29RunningSegment
public import Sharp.Spin29EndpointDual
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

theorem angular_fisher_of_segment_transport {d : ℕ} {A : Scheme d} {ν : Curve d}
    {u : Space d → ℝ} [IsProbabilityMeasure (law u)] {i j : Fin d} {T : ℝ}
    {K₁ : ℝ → ℝ} {I : ℝ → Space d}
    (hT : 0 < T) (hνT : ν T = law u)
    (hValid : A.Valid T) (hLaw : Law A.M ν)
    (hProb : ∀ s, 0 ≤ s → IsProbabilityMeasure (ν s)) (hne : i ≠ j)
    (hAccount : Turn.Account A ν i j T K₁)
    (hScore : ∀ s ∈ Ioo 0 T, SplitHeat.ScoreBound (ν s) i (I s i))
    (hInv : ∀ s ∈ Ioo 0 T, ∀ k, 1/(A.p s k) ≤ A.M s k)
    (K₂ K₂dot : ℝ → ℝ) (hKpos : 0 ≤ K₂ T) (hKzero : K₂ 0 = 0)
    (hKcont : ContinuousOn K₂ (Icc 0 T))
    (hKderiv : ∀ s ∈ Ioo 0 T, HasDerivAt K₂ (K₂dot s) s)
    (hKrate : ∀ s ∈ Ioo 0 T,
      K₁ s + (4*s^2*(A.M s i-A.M s j)^2/(A.M s j))*I s i ≤ K₂dot s)
    (hTail : Tails (law u)) (hDetect : Detect (law u)) (hu : TagFields u) :
    ∫ x, (rot i j u x)^2 ∂law u ≤ K₂ T/T^2 := by
  apply angular_fisher_of_polynomial_closure hTail hDetect hu
  intro n f hf
  let N := max 2 n
  have hN : 2 ≤ N := le_max_left _ _
  let Q : ℝ → Trial d N := source hN (fun _ => 0)
  have hQ : ∀ B : Module.Basis (Fin (Module.finrank ℝ (Trial d N))) ℝ
      (Trial d N), ContinuousOn (fun t => B.equivFun (Q t)) (Icc 0 T) := by
    intro B
    exact source_cont hN (fun _ => continuousOn_const) B
  let P : ℝ → (Unit → Scalar d) → Prop := fun t g =>
    ∀ r : ℝ, 0 ≤ (∫ x, g () x^2 ∂ν t) -
      2*r*t*(∫ x, rot i j (g ()) x ∂ν t) + r^2*K₂ t
  have hInit : ∀ g : Unit → Scalar d, (∀ q, Poly N (g q)) → P 0 g := by
    intro g hg r
    have hsquare : 0 ≤ ∫ x, (g () x)^2 ∂ν 0 := integral_nonneg fun x => sq_nonneg _
    simpa [P,hKzero] using hsquare
  have hStep : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
      ∀ F : Unit → ℝ → Space d → ℝ, (∀ q, Running A.M a b Q (F q)) →
        P a (fun q => F q a) → P b (fun q => F q b) := by
    intro a b ha hab hb F hF hstart r
    have hlocal := running_second_transport_segment ha hab hb hValid hLaw hProb
      hne hAccount hN (hF ()) hScore hInv
      (hKcont.mono (Icc_subset_Icc ha hb))
      (fun s hs => hKderiv s ⟨ha.trans_lt hs.1,hs.2.trans_le hb⟩) hKrate r
    have hleft := hstart r
    simpa [P,spinEnergy,spinRotation] using hleft.trans hlocal
  have hglobal := propagate hQ hT.le hValid.continuous_M P hInit hStep
  have hpolyN : Poly N f := hf.mono (le_max_right _ _)
  have hquad : ∀ r : ℝ, 0 ≤ (∫ x, f x^2 ∂law u) -
      2*r*T*(∫ x, rot i j f x ∂law u) + r^2*K₂ T := by
    intro r
    have hh := hglobal (fun _ : Unit => f) (fun _ => hpolyN) r
    simpa [P,hνT] using hh
  have hweak := endpoint_weak_dual hT hKpos hquad
  have hT2 : 0 < T^2 := sq_pos_of_pos hT
  have hdiv := div_le_div_of_nonneg_right hweak hT2.le
  field_simp [ne_of_gt hT2] at hdiv ⊢
  nlinarith [hdiv]

end Dual
end
end Landau.Sharp
