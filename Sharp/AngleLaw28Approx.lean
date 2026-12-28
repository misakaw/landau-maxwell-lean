module
public import Sharp.AngleLaw28Noncentral
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AngleLaw28

/-- Forward composition in physical time: at stage `i+1` the `i`th angular
Gaussian transition acts on the stage-`i` Fourier transform. -/
def composeFourier (v : ℕ → ℝ) (Q : ℕ → Space 2) (φ : Space 2 → ℂ) :
    ℕ → Space 2 → ℂ
  | 0 => φ
  | i+1 => fun k => fourierStep (v i) (Q i) (composeFourier v Q φ i) k

def pointFourier (z : Space 2) (k : Space 2) : ℂ :=
  Complex.exp (Complex.I * (phase k z : ℂ))

def arcFourierData (q δ : ℝ) (N i : ℕ) : ℝ × Space 2 :=
  (1-Arc.lost q N i,
    angularNoiseCovariance (1-Arc.lost q N i) ((Arc.clock q N i)^8) δ)

def arcFourierIter (q δ : ℝ) (N : ℕ) (z : Space 2) : ℕ → Space 2 → ℂ
  | 0 => pointFourier z
  | i+1 => fun k => fourierStep (arcFourierData q δ N i).1
      (arcFourierData q δ N i).2 (arcFourierIter q δ N z i) k

theorem arcFourierIter_eq_noncentralPrefix (q δ : ℝ) (N i : ℕ)
    (hq : q ∈ Icc (1/2:ℝ) 1) (hN : 0 < N) (z : Space 2) :
    arcFourierIter q δ N z i = noncentralPrefixFourier q δ N i z := by
  induction i with
  | zero =>
      funext k
      rw [arcFourierIter,noncentralPrefixFourier_zero q δ N hq hN z k,pointFourier]
  | succ i ih =>
      funext k
      rw [arcFourierIter,noncentralPrefixFourier_succ q δ N i hq hN z k]
      rw [ih]
      rfl

/-- A local consistency bound for the exact finite Fourier transition.
It is the only analytic input needed by the finite-time telescoping lemma. -/
def LocalFourierConsistency (F : ℝ → Space 2 → ℂ) (q δ : ℝ) (N : ℕ)
    (R ε : ℝ) : Prop :=
  ∀ i, i < N → ∀ k, frequencyEnergy k ≤ R →
    ‖fourierStep (arcFourierData q δ N i).1 (arcFourierData q δ N i).2
        (F (Arc.clockTime q N i)) k -
      F (Arc.clockTime q N (i+1)) k‖ ≤
        ε*(Arc.clockTime q N (i+1)-Arc.clockTime q N i)

theorem arcFourierIter_error_bound (F : ℝ → Space 2 → ℂ)
    (q δ R ε : ℝ) (N : ℕ) (z : Space 2)
    (hq : q ∈ Icc (1/2:ℝ) 1) (hδ : δ ∈ Icc (0:ℝ) 1)
    (hN : 0 < N)
    (hinit : ∀ k, F 0 k = pointFourier z k)
    (hlocal : LocalFourierConsistency F q δ N R ε)
    {i : ℕ} (hi : i ≤ N) :
    ∀ k, frequencyEnergy k ≤ R →
      ‖arcFourierIter q δ N z i k - F (Arc.clockTime q N i) k‖ ≤
        ε*Arc.clockTime q N i := by
  induction i with
  | zero =>
      intro k hk
      rw [arcFourierIter,Arc.clockTime_start hq hN]
      rw [hinit k]
      simp [pointFourier]
  | succ i ih =>
      have hiN : i < N := by omega
      have hprev := ih (by omega)
      have hclock := Arc.clock_range hq hN i
      have hlost := Arc.lost_range hq hN i
      let v := 1-Arc.lost q N i
      let Q := angularNoiseCovariance v ((Arc.clock q N i)^8) δ
      have hv : v ∈ Icc (0:ℝ) 1 := by
        dsimp [v]
        have hlost01 := Arc.lost_le hq hN i
        constructor
        · linarith [hlost01.2]
        · linarith [hlost01.1]
      have hRclock : (Arc.clock q N i)^8 ∈ Icc (0:ℝ) 1 := by
        constructor
        · positivity
        · exact (pow_le_one₀ (le_of_lt hclock.1) hclock.2)
      have hQ : ∀ j, 0 ≤ Q j := by
        intro j
        dsimp [Q]
        exact angularNoiseCovariance_nonneg hv hRclock hδ j
      have hcontract := fourierStep_nonexpansive hv hQ
        (arcFourierIter q δ N z i) (F (Arc.clockTime q N i))
        (fun κ hκ => hprev κ hκ)
      intro k hk
      calc
        ‖arcFourierIter q δ N z (i+1) k-F (Arc.clockTime q N (i+1)) k‖ ≤
            ‖fourierStep v Q (arcFourierIter q δ N z i) k-
                fourierStep v Q (F (Arc.clockTime q N i)) k‖+
              ‖fourierStep v Q (F (Arc.clockTime q N i)) k-
                F (Arc.clockTime q N (i+1)) k‖ := by
                  rw [arcFourierIter]
                  dsimp [v,Q,arcFourierData]
                  have heq :
                      fourierStep (1-Arc.lost q N i)
                          (angularNoiseCovariance (1-Arc.lost q N i)
                            ((Arc.clock q N i)^8) δ)
                          (arcFourierIter q δ N z i) k -
                        F (Arc.clockTime q N (i+1)) k =
                      (fourierStep (1-Arc.lost q N i)
                          (angularNoiseCovariance (1-Arc.lost q N i)
                            ((Arc.clock q N i)^8) δ)
                          (arcFourierIter q δ N z i) k -
                        fourierStep (1-Arc.lost q N i)
                          (angularNoiseCovariance (1-Arc.lost q N i)
                            ((Arc.clock q N i)^8) δ)
                          (F (Arc.clockTime q N i)) k) +
                      (fourierStep (1-Arc.lost q N i)
                          (angularNoiseCovariance (1-Arc.lost q N i)
                            ((Arc.clock q N i)^8) δ)
                          (F (Arc.clockTime q N i)) k -
                        F (Arc.clockTime q N (i+1)) k) := by ring
                  rw [heq]
                  exact norm_add_le _ _
        _ ≤ ε*Arc.clockTime q N i+
              ε*(Arc.clockTime q N (i+1)-Arc.clockTime q N i) :=
                add_le_add (hcontract k hk) (hlocal i hiN k hk)
        _ = ε*Arc.clockTime q N (i+1) := by ring

/-- Uniform first-order consistency of the true one-step Fourier Taylor
formula along every logarithmic Arc mesh. -/
def UniformArcFourierConsistency (F : ℝ → Space 2 → ℂ) (q δ R : ℝ) : Prop :=
  ∀ ε, 0 < ε → ∃ η, 0 < η ∧ ∀ N, 2 ≤ N → ∀ i, i < N →
    ∀ k, frequencyEnergy k ≤ R →
      Arc.clockTime q N (i+1)-Arc.clockTime q N i < η →
      ‖fourierStep (arcFourierData q δ N i).1 (arcFourierData q δ N i).2
          (F (Arc.clockTime q N i)) k -
        F (Arc.clockTime q N (i+1)) k‖ ≤
          ε*(Arc.clockTime q N (i+1)-Arc.clockTime q N i)

/-- A uniform one-step Taylor estimate plus the exact nonexpansive mixture
recursion implies convergence of the full noncentral Gaussian mixture to the
actual Fourier solution at the terminal physical time. -/
theorem arcFourierIter_tendsto (F : ℝ → Space 2 → ℂ)
    (q δ R : ℝ) (z : Space 2)
    (hq : q ∈ Icc (1/2:ℝ) 1)
    (hδ : δ ∈ Icc (0:ℝ) 1)
    (hinit : ∀ k, F 0 k = pointFourier z k)
    (hcons : UniformArcFourierConsistency F q δ R) :
    ∀ k, frequencyEnergy k ≤ R →
      Tendsto (fun N => arcFourierIter q δ N z N k) atTop
        (𝓝 (F (-Real.log q) k)) := by
  intro k hk
  apply Metric.tendsto_atTop.2
  intro ε hε
  let T := -Real.log q
  have hT : 0 ≤ T := by
    dsimp [T]
    have hqpos : 0 < q := by linarith [hq.1]
    exact neg_nonneg.mpr ((Real.log_nonpos_iff hqpos.le).2 hq.2)
  obtain ⟨η,hη,hconsε⟩ := hcons (ε/(T+1)) (div_pos hε (by linarith))
  have hmesh : Tendsto (fun N : ℕ => (2:ℝ)/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hEv : ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ (2:ℝ)/(N:ℝ) < η := by
    filter_upwards [eventually_gt_atTop 1,
      hmesh.eventually (Iio_mem_nhds hη)] with N hNbig hNmesh
    exact ⟨by omega,hNmesh⟩
  obtain ⟨N₀,hN₀⟩ := (eventually_atTop.1 hEv)
  refine ⟨N₀,?_⟩
  intro N hNN₀
  obtain ⟨hN2,hNmesh⟩ := hN₀ N hNN₀
  have hNpos : 0 < N := by omega
  have hlocal : LocalFourierConsistency F q δ N R (ε/(T+1)) := by
    intro i hi k' hk'
    have hdtBound := Arc.lost_time_le hq hNpos hN2 i
    have hdtη : Arc.clockTime q N (i+1)-Arc.clockTime q N i < η := by
      rw [Arc.clockTime_step hq hNpos i]
      exact lt_of_le_of_lt hdtBound hNmesh
    exact hconsε N hN2 i hi k' hk' hdtη
  have herr := arcFourierIter_error_bound F q δ R (ε/(T+1)) N z
    hq hδ hNpos hinit hlocal (i:=N) le_rfl k hk
  rw [Arc.clockTime_end q hNpos] at herr
  rw [dist_eq_norm]
  have hfinal : ε/(T+1)*T < ε := by
    have hden : 0 < T+1 := by linarith
    have hfrac : T/(T+1) < 1 := (div_lt_one hden).2 (by linarith)
    calc
      ε/(T+1)*T = ε*(T/(T+1)) := by ring
      _ < ε*1 := mul_lt_mul_of_pos_left hfrac hε
      _ = ε := by ring
  exact lt_of_le_of_lt (by simpa [T] using herr) (by simpa [T] using hfinal)

end AngleLaw28
end
end Landau.Sharp
