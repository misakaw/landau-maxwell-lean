module

public import Landau.WalkParameter

@[expose] public section

/-! Synchronous coupling of two chains, with a vanishingly small penalty
for the size of the first chain. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000



variable {d : ℕ} {U V : System d} {C δ ε : ℝ}

abbrev Couple (d : ℕ) := Space d × Space d
def penalty (ε : ℝ) (z : Couple d) := r2 (z.1-z.2) + ε * weight z.1

@[fun_prop] theorem penalty_cont (ε : ℝ) : Continuous (penalty (d := d) ε) := by
  unfold penalty
  fun_prop

theorem penalty_nonneg (he : 0 ≤ ε) (z : Couple d) : 0 ≤ penalty ε z :=
  add_nonneg (r2_nonneg _) (mul_nonneg he (weight_pos _).le)

def coupled (U V : System d) (δ : ℝ) (k : ℕ) (i : Event d) (z : Couple d) : Couple d :=
  (U.step δ k i z.1,V.step δ k i z.2)

theorem coupled_meas (U V : System d) (δ : ℝ) (k : ℕ) (i : Event d) :
    Measurable (coupled U V δ k i) :=
  ((U.step_meas _ _ _).comp measurable_fst).prodMk ((V.step_meas _ _ _).comp measurable_snd)

def coupling (U V : System d) (δ : ℝ) (k : ℕ) :=
  run (coupled U V δ) (Measure.dirac 0) k

theorem coupling_prob [NeZero d] (U V : System d) (δ : ℝ) (k : ℕ) :
    IsProbabilityMeasure (coupling U V δ k) :=
  run_prob (coupled_meas U V δ) k

theorem marginal_fst (U V : System d) (δ : ℝ) (k : ℕ) :
    (coupling U V δ k).map Prod.fst = U.law (Measure.dirac 0) δ k := by
  rw [coupling,project (coupled_meas U V δ) (U.step_meas δ) measurable_fst
    (fun _ _ _ => rfl),Measure.map_dirac]
  rfl

theorem marginal_snd (U V : System d) (δ : ℝ) (k : ℕ) :
    (coupling U V δ k).map Prod.snd = V.law (Measure.dirac 0) δ k := by
  rw [coupling,project (coupled_meas U V δ) (V.step_meas δ) measurable_snd
    (fun _ _ _ => rfl),Measure.map_dirac]
  rfl

theorem System.Near.pair_step (h : U.Near V C ε) (hg : U.Growth C 1) (he : 0 ≤ ε)
    (hδ : 0 ≤ δ) (hs : δ ≤ 1) {k : ℕ} (hk : k*δ ≤ 1) (z : Couple d) (a : Channel d) :
    (penalty ε (coupled U V δ k (a,true) z)+penalty ε (coupled U V δ k (a,false) z))/2 ≤
      (1+(4+3*C)*δ)*penalty ε z := by
  have ht : k*δ ∈ Icc (0:ℝ) 1 := ⟨by positivity,hk⟩
  have hw := move_weight z.1 _ _ hδ hs (hg.drift_bound z.1) (hg.noise_bound a _ ht z.1)
  have ha := h.drift z.1 z.2
  have hb := h.noise a _ ht z.1 z.2
  have hm := move_growth (z.1-z.2) (U.drift z.1 - V.drift z.2)
    (U.noise a (k*δ) z.1 - V.noise a (k*δ) z.2) hδ hs
  simp only [penalty,coupled,System.step,System.jump,move_diff]
  linarith only [hm,mul_le_mul_of_nonneg_left hw he,mul_le_mul_of_nonneg_left ha hδ,
    mul_le_mul_of_nonneg_left hb hδ,mul_nonneg hδ (r2_nonneg (z.1-z.2))]

theorem System.Near.penalty_bound [NeZero d] (h : U.Near V C ε) (hg : U.Growth C 1)
    (he : 0 ≤ ε) (hδ : 0 ≤ δ) (hs : δ ≤ 1) {k : ℕ} (hk : k*δ ≤ 1) :
    Integrable (penalty ε) (coupling U V δ k) ∧
      (∫ z, penalty ε z ∂coupling U V δ k) ≤ Real.exp (4+3*C) * ε := by
  have hc := hg.nonneg
  have hu : ∀ j, j < k → ∀ z, uniform (fun i => penalty ε (coupled U V δ j i z)) ≤
      (1+(4+3*C)*δ)*penalty ε z := by
    intro j hj z
    rw [uniform_pair]
    exact uniform_le (h.pair_step hg he hδ hs
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) hδ).trans hk) z)
  have h₀ := grow (μ := Measure.dirac 0) (by positivity : 0 ≤ 4+3*C) hδ hk
    (coupled_meas U V δ) (penalty_cont ε).measurable (penalty_nonneg he) hu
    (integrable_dirac eNorm_lt_top)
  refine ⟨h₀.1,h₀.2.trans_eq ?_⟩
  rw [integral_dirac]
  simp [penalty,weight,r2]

end
end Landau.Velocity.Walk
