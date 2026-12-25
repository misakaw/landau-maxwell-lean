module
public import Sharp.Dominant
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000



variable {d : ℕ} {g : ℝ → ℝ → ℝ} {a b : ℝ}

/-- Entropy gained from adding noise in the first parameter decreases
when the noise in the second parameter is increased. -/
def DiminishingGain (g : ℝ → ℝ → ℝ) : Prop :=
  ∀ r s l t, 0 ≤ r → r ≤ s → 0 ≤ l → l ≤ t →
    0 ≤ g s t - g r t ∧ g s t - g r t ≤ g s l - g r l

def bridgeTerm (g : ℝ → ℝ → ℝ) (v : Space d) (a : ℝ) (w : Space d) :=
  gauss 2 w * g (r2 (w + a • v)) (r2 w)

def bridgeCenter (v : Space d) (a b : ℝ) : Space d := -((a+b) • v)

theorem bridge_swap (v w : Space d) (a b : ℝ) :
    r2 (bridgeCenter v a b - w + a • v) = r2 (w + b • v) := by
  unfold r2 bridgeCenter
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem bridge_order (v w : Space d) (a b : ℝ) :
    (b-a)*(r2 (bridgeCenter v a b-w)-r2 w) =
      (b+a)*(r2 (w+b • v)-r2 (w+a • v)) := by
  unfold r2 bridgeCenter
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem bridge_half (hg : DiminishingGain g) (v w : Space d)
    (ha : 0 ≤ a) (hb : a < b) (hw : r2 (w+a • v) ≤ r2 (w+b • v)) :
    let y := bridgeCenter v a b-w
    bridgeTerm g v a w + bridgeTerm g v a y ≤
      bridgeTerm g v b w + bridgeTerm g v b y := by
  let y := bridgeCenter v a b-w
  have h : r2 w ≤ r2 y := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hb)
    rw [show (b-a)*(r2 y-r2 w) = _ from bridge_order v w a b]
    exact mul_nonneg (by linarith) (sub_nonneg.mpr hw)
  have hW : gauss 2 y ≤ gauss 2 w := by
    unfold gauss
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  obtain ⟨hn,hs⟩ := hg _ _ _ _ (r2_nonneg _) hw (r2_nonneg _) h
  have hi := mul_le_mul hW hs hn (gauss_pos w (by norm_num : (0:ℝ)<2)).le
  have h₁ : r2 (y+a • v) = r2 (w+b • v) := bridge_swap v w a b
  have h₂ : r2 (y+b • v) = r2 (w+a • v) := by
    rw [show y = bridgeCenter v b a-w by unfold y bridgeCenter; rw [add_comm a] ]
    exact bridge_swap v w b a
  change bridgeTerm g v a w + bridgeTerm g v a y ≤ bridgeTerm g v b w + bridgeTerm g v b y
  unfold bridgeTerm
  rw [h₁,h₂]
  linarith only [hi]

theorem bridge_pair (hg : DiminishingGain g) (v w : Space d)
    (ha : 0 ≤ a) (hb : a < b) :
    let y := bridgeCenter v a b-w
    bridgeTerm g v a w + bridgeTerm g v a y ≤
      bridgeTerm g v b w + bridgeTerm g v b y := by
  rcases le_total (r2 (w+a • v)) (r2 (w+b • v)) with hw|hw
  · exact bridge_half hg v w ha hb hw
  have h : r2 (bridgeCenter v a b-w+a • v) ≤ r2 (bridgeCenter v a b-w+b • v) := by
    rw [bridge_swap,show bridgeCenter v a b = bridgeCenter v b a by
      unfold bridgeCenter;rw [add_comm a],bridge_swap]
    exact hw
  have he := bridge_half hg v (bridgeCenter v a b-w) ha hb h
  dsimp only at he ⊢
  rw [sub_sub_cancel] at he
  linarith only [he]

/-- Central inversion about the midpoint exchanges the two quadratic
parameters while ordering the Gaussian weights in the needed direction. -/
theorem bridge_average (hg : DiminishingGain g) (v : Space d)
    (ha : 0 ≤ a) (hb : a ≤ b) (hi : Integrable (bridgeTerm g v a))
    (hj : Integrable (bridgeTerm g v b)) :
    (∫ w, bridgeTerm g v a w) ≤ ∫ w, bridgeTerm g v b w := by
  rcases hb.eq_or_lt with e|e
  · rw [e]
  let c := bridgeCenter v a b
  have hp := volume.measurePreserving_sub_left c
  have hu : Integrable (fun w => bridgeTerm g v a (c-w)) :=
    hp.integrable_comp_of_integrable hi
  have hl : Integrable (fun w => bridgeTerm g v b (c-w)) :=
    hp.integrable_comp_of_integrable hj
  have h := integral_mono (hi.add hu) (hj.add hl) (fun w => bridge_pair hg v w ha e)
  simp only [Pi.add_apply] at h
  rw [integral_add hi hu,integral_add hj hl,integral_sub_left_eq_self,
    integral_sub_left_eq_self] at h
  linarith only [h]

#print axioms bridge_average

end
end Landau.Sharp
