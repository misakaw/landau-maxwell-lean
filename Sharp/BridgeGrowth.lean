module
public import Sharp.LineMoment
public import Sharp.BridgeSign
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

structure BridgeDensities (p : ℝ → ℝ → ℝ → ℝ) (L K : ℝ) : Prop where
  joint : Measurable (fun z : (ℝ × ℝ) × ℝ => p z.1.1 z.1.2 z.2)
  bound : ∀ r l, 0 ≤ r → 0 ≤ l → ∀ x, 0 < p r l x ∧ p r l x ≤ L
  density_integrable : ∀ r l, 0 ≤ r → 0 ≤ l → Integrable (p r l) volume
  density_mass : ∀ r l, 0 ≤ r → 0 ≤ l → (∫ x, p r l x) = 1
  moment_integrable : ∀ r l, 0 ≤ r → 0 ≤ l → Integrable (fun x => x^2*p r l x) volume
  moment_bound : ∀ r l, 0 ≤ r → 0 ≤ l → (∫ x, x^2*p r l x) ≤ K*(1+r+l)
  K_nonneg : 0 ≤ K

theorem bridge_density {p : ℝ → ℝ → ℝ → ℝ} {L K : ℝ}
    (hp : BridgeDensities p L K) (r l : ℝ) (hr : 0 ≤ r) (hl : 0 ≤ l) :
    EntropyDensity (p r l) := by
  have hm : Measurable (p r l) := by
    have h := hp.joint.comp (by fun_prop : Measurable (fun x : ℝ => ((r,l),x)))
    exact h
  have hpos : ∀ x, 0 < p r l x := fun x => (hp.bound r l hr hl x).1
  have hbound : ∀ x, p r l x ≤ L := fun x => (hp.bound r l hr hl x).2
  exact (entropy_moment hm hpos hbound (hp.density_integrable r l hr hl)
    (hp.density_mass r l hr hl) (hp.moment_integrable r l hr hl)).1

private theorem bridge_entropy_measurable {p : ℝ → ℝ → ℝ → ℝ} {L K : ℝ}
    (hp : BridgeDensities p L K) : Measurable (fun q : ℝ × ℝ => noiseEntropy p q.1 q.2) := by
  let F : (ℝ × ℝ) × ℝ → ℝ := fun z => lineEnergy (p z.1.1 z.1.2) z.2
  have hFm : Measurable F := by
    dsimp [F, lineEnergy]
    exact hp.joint.mul (Real.measurable_log.comp hp.joint)
  have hInt := hFm.stronglyMeasurable.integral_prod_right' (ν := volume)
  change Measurable (fun q : ℝ × ℝ => -∫ z, lineEnergy (p q.1 q.2) z)
  exact hInt.neg.measurable

theorem bridge_finite {p : ℝ → ℝ → ℝ → ℝ} {L K : ℝ} {d : ℕ}
    (hp : BridgeDensities p L K) (v : Space d) (a : ℝ) :
    Integrable (bridgeTerm (noiseEntropy p) v a) := by
  have hgauss : Integrable (gauss (d := d) 2) := integrable_gauss d (by norm_num)
  have hpair (i : Fin d) : Integrable (fun w : Space d => w i ^ 2 * gauss 2 w) := by
    have h := (mean_gauss_pair i i (by norm_num : (0:ℝ)<2)).integrable
    exact h.congr (ae_of_all _ fun w => by simp [pow_two])
  have hbase : Integrable (fun w : Space d => r2 w * gauss 2 w) := by
    have hs : Integrable (fun w : Space d => ∑ i, (w i)^2 * gauss 2 w) :=
      integrable_finsetSum _ (fun i _ => hpair i)
    exact hs.congr (ae_of_all _ fun w => by simp [r2, Finset.sum_mul])
  have hshift : Integrable (fun w : Space d => gauss 2 w * r2 (w+a • v)) := by
    let S := r2 (a • v)
    have hdom : Integrable (fun w : Space d =>
        2*(r2 w*gauss 2 w) + 2*S*gauss 2 w) :=
      (hbase.const_mul 2).add (hgauss.const_mul (2*S))
    apply hdom.mono'
      (((smooth_gauss (d := d) 2).continuous.measurable.mul
        (show Measurable (fun w : Space d => r2 (w+a • v)) by unfold r2; fun_prop)).aestronglyMeasurable)
    filter_upwards with w
    have htri := r2_triangle w (a • v)
    have hG : 0 ≤ gauss 2 w := le_of_lt (gauss_pos w (by norm_num))
    rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg hG (r2_nonneg _))]
    dsimp [S]
    nlinarith [mul_le_mul_of_nonneg_left htri hG]
  have hweight : Integrable (fun w : Space d =>
      (L+K+gaussMass)*gauss 2 w + K*(gauss 2 w*r2 (w+a • v)) +
        K*(r2 w*gauss 2 w)) := by
    exact ((hgauss.const_mul (L+K+gaussMass)).add
      (hshift.const_mul K)).add (hbase.const_mul K)
  have htermMeas : Measurable (bridgeTerm (noiseEntropy p) v a) := by
    unfold bridgeTerm
    exact (smooth_gauss (d := d) 2).continuous.measurable.mul
      ((bridge_entropy_measurable hp).comp (show Measurable (fun w : Space d =>
        (r2 (w+a • v),r2 w)) by unfold r2; fun_prop))
  apply hweight.mono' htermMeas.aestronglyMeasurable
  filter_upwards with w
  let r := r2 (w+a • v)
  let l := r2 w
  have hr : 0 ≤ r := r2_nonneg _
  have hl : 0 ≤ l := r2_nonneg _
  have hE := (entropy_moment
    (by
      have h := hp.joint.comp
        (by fun_prop : Measurable (fun x : ℝ => ((r,l),x)))
      exact h)
    (fun x => (hp.bound r l hr hl x).1)
    (fun x => (hp.bound r l hr hl x).2)
    (hp.density_integrable r l hr hl) (hp.density_mass r l hr hl)
    (hp.moment_integrable r l hr hl)).2
  have hmom := hp.moment_bound r l hr hl
  have hgauss0 : 0 ≤ gauss 2 w := le_of_lt (gauss_pos w (by norm_num))
  have hnorm : ‖bridgeTerm (noiseEntropy p) v a w‖ ≤
      (L+K+gaussMass)*gauss 2 w + K*(gauss 2 w*r2 (w+a • v)) +
        K*(r2 w*gauss 2 w) := by
    unfold bridgeTerm noiseEntropy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hgauss0]
    have hEnt : |lineEntropy (p r l)| ≤ L+K*(1+r+l)+gaussMass := by
      exact hE.trans (by linarith)
    calc
      gauss 2 w * |lineEntropy (p r l)| ≤
          gauss 2 w * (L+K*(1+r+l)+gaussMass) :=
        mul_le_mul_of_nonneg_left hEnt hgauss0
      _ = (L+K+gaussMass)*gauss 2 w + K*(gauss 2 w*r2 (w+a • v)) +
          K*(r2 w*gauss 2 w) := by dsimp [r,l]; ring
  exact hnorm

#print axioms bridge_density
#print axioms bridge_finite
end
end Landau.Sharp
