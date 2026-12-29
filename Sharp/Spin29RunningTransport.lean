module
public import Sharp.Spin29VariableControl
public import Sharp.Spin29AccountRestrict
public import Sharp.Spin29RunningIdentities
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

/-- Second angular transport along an actual polynomial backward path. The
energy and mixed rotation derivative identities are the analytic transport
inputs; `hScore` is discharged from the branch score bound and the path's
polynomiality. -/
theorem running_second_transport {d : ℕ} {A : Scheme d} {ν : Curve d}
    {i j : Fin d} {T : ℝ} {K₁ K₂ K₂dot : ℝ → ℝ}
    {I : ℝ → Space d}
    {n : ℕ} {F : ℝ → Scalar d}
    (hT : 0 ≤ T) (hValid : A.Valid T) (hLaw : Law A.M ν)
    (hProb : ∀ s, 0 ≤ s → IsProbabilityMeasure (ν s)) (hne : i ≠ j)
    (hAccount : Turn.Account A ν i j T K₁)
    (hn : 2 ≤ n)
    (hRun : Running A.M 0 T (source hn (fun _ => 0)) F)
    (hScore : ∀ s ∈ Ioo 0 T, SplitHeat.ScoreBound (ν s) i (I s i))
    (hMpos : ∀ s ∈ Ioo 0 T, 0 < A.M s j)
    (hinv : ∀ s ∈ Ioo 0 T, ∀ k, 1/(A.p s k) ≤ A.M s k)
    (hKcont : ContinuousOn K₂ (Icc 0 T))
    (hKderiv : ∀ s ∈ Ioo 0 T, HasDerivAt K₂ (K₂dot s) s)
    (hKrate : ∀ s ∈ Ioo 0 T,
      K₁ s + (4*s^2*(A.M s i-A.M s j)^2/(A.M s j))*I s i ≤ K₂dot s)
    (hKzero : K₂ 0 = 0) :
    ∀ r : ℝ, 0 ≤ spinEnergy ν F T - 2*r*T*spinRotation ν F i j T + r^2*K₂ T := by
  let E := spinEnergy ν F
  let R := spinRotation ν F i j
  let Dval := spinDirichlet A ν F
  let G := spinDissipation A ν F
  let J := spinAxisEnergy ν F j
  let S := spinMixed ν F i j
  have hEcont : ContinuousOn E (Icc 0 T) := by
    intro s hs
    exact ((hRun.2 s hs).sq.mean_cont hLaw (fun _ hx => hx.1) hs)
  have hRcont : ContinuousOn R (Icc 0 T) := by
    intro s hs
    exact (((hRun.2 s hs).spin i j).mean_cont hLaw (fun _ hx => hx.1) hs)
  have hEderiv : ∀ s ∈ Ioo 0 T, HasDerivAt E (2*G s) s := by
    intro s hs
    simpa [E,G] using spin_energy_deriv hn hLaw le_rfl hRun hs
  have hRderiv : ∀ s ∈ Ioo 0 T,
      HasDerivAt R (-2*(A.M s i-A.M s j)*S s) s := by
    intro s hs
    simpa [R,S,spinRotation,spinMixed] using
      (spin_rotation_deriv hn hLaw le_rfl hRun hs)
  have hEnergy : ∀ s ∈ Ioo 0 T, Dval s ≤ G s := by
    intro s hs
    exact (spin_energy_bounds hLaw hs.1.le hValid.dim (hRun.1 s)
      (fun k => (hValid.positive s ⟨hs.1,hs.2.le⟩ k).le) (hinv s hs) j).1
  have hAxisEnergy : ∀ s ∈ Ioo 0 T, A.M s j*J s ≤ G s := by
    intro s hs
    exact (spin_energy_bounds hLaw hs.1.le hValid.dim (hRun.1 s)
      (fun k => (hValid.positive s ⟨hs.1,hs.2.le⟩ k).le) (hinv s hs) j).2
  have hEzero : 0 ≤ E 0 := integral_nonneg fun x => sq_nonneg (F 0 x)
  have hRdef : ∀ s, R s = ∫ x, rot i j (F s) x ∂ν s := by intro s; rfl
  have hDdef : ∀ s, Dval s = ∫ x, Turn.dirichlet (A.p s) (F s) x ∂ν s := by intro s; rfl
  have hJdef : ∀ s, J s = ∫ x, (D j (F s) x)^2 ∂ν s := by intro s; rfl
  have hSdef : ∀ s, S s = -∫ x, D i (D j (F s)) x ∂ν s := by intro s; rfl
  have hFirst : ∀ s ∈ Ioo 0 T, ∀ r : ℝ,
      0 ≤ Dval s - 2*r*R s + r^2*K₁ s := by
    intro s hs r
    have hpoly : Poly n (F s) := hRun.1 s
    have hcmp := Turn.first_control_at hValid hs.1.le hs.2.le hLaw hProb hne
      hAccount r hpoly
    rw [← hDdef s, ← hRdef s] at hcmp
    nlinarith [hcmp]
  have hScore' : ∀ s ∈ Ioo 0 T, ∀ r : ℝ,
      2*(-2*r*s*(A.M s i-A.M s j))*S s ≤
        A.M s j*J s +
          (4*r^2*s^2*(A.M s i-A.M s j)^2/(A.M s j))*I s i := by
    intro s hs r
    have hbound := SplitHeat.signed_score_bound (hScore s hs)
      (one_div_pos.mpr (hMpos s hs))
      ((hRun.1 s).dx j)
      (a:=-2*r*s*(A.M s i-A.M s j)) (w:=1/(A.M s j))
    rw [hSdef s, hJdef s]
    convert hbound using 1
    · field_simp [ne_of_gt (hMpos s hs)]
    · field_simp [ne_of_gt (hMpos s hs)]
      ring
  exact Turn.second_control_transport_variable hT hEcont hRcont hKcont
    hEderiv hRderiv hKderiv hFirst hEnergy hAxisEnergy hScore' hKrate
    hKzero hEzero

end Dual
end
end Landau.Sharp
