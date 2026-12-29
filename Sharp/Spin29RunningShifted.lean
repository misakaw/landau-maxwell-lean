module
public import Sharp.Spin29ShiftControl
public import Sharp.Spin29RunningIdentities
public import Sharp.Spin29AccountRestrict
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular
theorem running_second_transport_shifted {d : ℕ} {A : Scheme d} {ν : Curve d}
    {i j : Fin d} {T c a b : ℝ} {K₁ K₂ K₂dot : ℝ → ℝ}
    {I : ℝ → Space d}
    {n : ℕ} {F : ℝ → Scalar d}
    (hc0 : 0 ≤ c) (hca : c ≤ a) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hValid : A.Valid T) (hLaw : Law A.M ν)
    (hProb : ∀ s, 0 ≤ s → IsProbabilityMeasure (ν s)) (hne : i ≠ j)
    (hAccount : Turn.Account A ν i j T K₁) (hn : 2 ≤ n)
    (hRun : Running A.M a b (source hn (fun _ => 0)) F)
    (hScore : ∀ s ∈ Ioo c T, SplitHeat.ScoreBound (ν s) i (I s i))
    (hInv : ∀ s ∈ Ioo c T, ∀ k, 1/(A.p s k) ≤ A.M s k)
    (hKcont : ContinuousOn K₂ (Icc a b))
    (hKderiv : ∀ s ∈ Ioo a b, HasDerivAt K₂ (K₂dot s) s)
    (hKrate : ∀ s ∈ Ioo c T,
      K₁ s + (4*(s-c)^2*(A.M s i-A.M s j)^2/(A.M s j))*I s i ≤ K₂dot s) :
    ∀ r : ℝ,
      spinEnergy ν F a - 2*r*(a-c)*spinRotation ν F i j a + r^2*K₂ a ≤
      spinEnergy ν F b - 2*r*(b-c)*spinRotation ν F i j b + r^2*K₂ b := by
  let E := spinEnergy ν F
  let R := spinRotation ν F i j
  let Dval := spinDirichlet A ν F
  let G := spinDissipation A ν F
  let J := spinAxisEnergy ν F j
  let S := spinMixed ν F i j
  have hEcont : ContinuousOn E (Icc a b) := by
    intro s hs
    exact ((hRun.2 s hs).sq.mean_cont hLaw (fun _ hx => ha.trans hx.1) hs)
  have hRcont : ContinuousOn R (Icc a b) := by
    intro s hs
    exact (((hRun.2 s hs).spin i j).mean_cont hLaw (fun _ hx => ha.trans hx.1) hs)
  have hEderiv : ∀ s ∈ Ioo a b, HasDerivAt E (2*G s) s := by
    intro s hs
    simpa [E,G] using spin_energy_deriv hn hLaw ha hRun hs
  have hRderiv : ∀ s ∈ Ioo a b,
      HasDerivAt R (-2*(A.M s i-A.M s j)*S s) s := by
    intro s hs
    simpa [R,S,spinRotation,spinMixed] using
      (spin_rotation_deriv hn hLaw ha hRun hs)
  have hFirst : ∀ s ∈ Ioo a b, ∀ r : ℝ,
      0 ≤ Dval s - 2*r*R s + r^2*K₁ s := by
    intro s hs r
    have hcmp := Turn.first_control_at hValid (ha.trans_lt hs.1).le
      (hs.2.trans_le hb).le
      hLaw hProb hne hAccount r (hRun.1 s)
    simpa [Dval,R,spinDirichlet,spinRotation] using (by nlinarith [hcmp])
  have hEnergy : ∀ s ∈ Ioo a b, Dval s ≤ G s := by
    intro s hs
    have hsT : s ∈ Ioo c T := ⟨hca.trans_lt hs.1,hs.2.trans_le hb⟩
    have hs0 : s ∈ Ioo 0 T := ⟨ha.trans_lt hs.1,hs.2.trans_le hb⟩
    exact (spin_energy_bounds hLaw (ha.trans_lt hs.1).le hValid.dim (hRun.1 s)
      (fun k => (hValid.positive s ⟨hs0.1, hs0.2.le⟩ k).le)
      (hInv s hsT) j).1
  have hAxisEnergy : ∀ s ∈ Ioo a b, A.M s j*J s ≤ G s := by
    intro s hs
    have hsT : s ∈ Ioo c T := ⟨hca.trans_lt hs.1,hs.2.trans_le hb⟩
    have hs0 : s ∈ Ioo 0 T := ⟨ha.trans_lt hs.1,hs.2.trans_le hb⟩
    exact (spin_energy_bounds hLaw (ha.trans_lt hs.1).le hValid.dim (hRun.1 s)
      (fun k => (hValid.positive s ⟨hs0.1, hs0.2.le⟩ k).le)
      (hInv s hsT) j).2
  have hScore' : ∀ s ∈ Ioo a b, ∀ r : ℝ,
      2*(-2*r*(s-c)*(A.M s i-A.M s j))*S s ≤ A.M s j*J s +
        (4*r^2*(s-c)^2*(A.M s i-A.M s j)^2/(A.M s j))*I s i := by
    intro s hs r
    have hsT : s ∈ Ioo c T := ⟨hca.trans_lt hs.1, hs.2.trans_le hb⟩
    have hs0 : s ∈ Ioo 0 T := ⟨hc0.trans_lt hsT.1, hsT.2⟩
    have hbound := SplitHeat.signed_score_bound (hScore s hsT)
      (one_div_pos.mpr (hValid.positive s ⟨hs0.1,hs0.2.le⟩ j))
      ((hRun.1 s).dx j) (a:=-2*r*(s-c)*(A.M s i-A.M s j)) (w:=1/(A.M s j))
    rw [show S s = -∫ x, D i (D j (F s)) x ∂ν s by rfl,
      show J s = ∫ x, (D j (F s) x)^2 ∂ν s by rfl]
    convert hbound using 1
    · field_simp [ne_of_gt (hValid.positive s ⟨hs0.1,hs0.2.le⟩ j)]
    · field_simp [ne_of_gt (hValid.positive s ⟨hs0.1,hs0.2.le⟩ j)]
      ring
  exact Turn.second_control_transport_shifted (c:=c) hab hEcont hRcont hKcont
    hEderiv hRderiv hKderiv hFirst hEnergy hAxisEnergy hScore'
    (fun s hs => hKrate s ⟨hca.trans_lt hs.1, hs.2.trans_le hb⟩)

end Dual
end
end Landau.Sharp
