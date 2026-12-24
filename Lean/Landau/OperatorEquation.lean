module

public import Landau.OrientedNoise

@[expose] public section

/-! Left sums and joint characteristic functions in the independent
Cartesian / angular coordinates of the physical equation. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


abbrev Diffusion (d : ℕ) := Axis d → ℝ → Space d → Space d

structure Represents (S : System d) (K : Diffusion d) : Prop where
  cart : ∀ i t x, S.noise (.inl i) t x = Real.sqrt (count d) • K (.inl i) t x
  up : ∀ (p : Edge d) t x, S.noise (.inr p.1) t x =
    Real.sqrt (count d / 2) • K (.inr p) t x
  down : ∀ (p : Edge d) t x, S.noise (.inr p.1.swap) t x =
    -(Real.sqrt (count d / 2) • K (.inr p) t x)
  diag : ∀ i t x, S.noise (.inr (i,i)) t x = 0

variable {K : Diffusion d} {S : System d}

theorem Represents.apply (h : Represents S K) (W : Channel d → ℝ) (t : ℝ) (x : Space d) :
    ∑ a, W a • S.noise a t x = ∑ i, oriented W i • K i t x := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,pair_sum
    (fun p => W (.inr p) • S.noise (.inr p) t x)
    (fun i => by rw [h.diag,smul_zero])]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [h.cart,oriented,smul_smul,mul_comm]
  · exact Finset.sum_congr rfl fun p _ => by
      rw [h.up,h.down,smul_neg,← sub_eq_add_neg,← sub_smul,smul_smul,mul_comm,oriented]

variable {Ω : Type} [MeasurableSpace Ω]

def itoStep (b : Space d → Space d) (K : Diffusion d) (B : Axis d → ℝ → Ω → ℝ)
    (V : ℝ → Ω → Space d) (s t : ℝ) (w : Ω) :=
  (t-s) • b (V s w) + ∑ a, (B a t w - B a s w) • K a s (V s w)

def itoSum (b : Space d → Space d) (K : Diffusion d) (B : Axis d → ℝ → Ω → ℝ)
    (V : ℝ → Ω → Space d) (z : Ω → Space d) (π : ℕ → ℝ) (N : ℕ) (w : Ω) :=
  z w + ∑ i ∈ Finset.range N, itoStep b K B V (π i) (π (i+1)) w

/-- Mean-square formulation, simultaneous drift and Itô left sums.
All deterministic partitions of sufficiently small mesh are allowed. -/
structure IntegralEquation (P : Measure Ω) (b : Space d → Space d) (K : Diffusion d)
    (B : Axis d → ℝ → Ω → ℝ) (V : ℝ → Ω → Space d) (z : Ω → Space d) : Prop where
  initial : V 0 =ᵐ[P] z
  measurable : ∀ t, Measurable (V t)
  paths : ∀ w, ContinuousOn (fun t => V t w) (Ici 0)
  limit : ∀ T : ℝ, 0 ≤ T → ∀ ε > 0, ∃ r > 0, ∀ (π : ℕ → ℝ) (N : ℕ),
    Partition π N T r →
      Integrable (fun w => r2 (V T w - itoSum b K B V z π N w)) P ∧
      (∫ w, r2 (V T w - itoSum b K B V z π N w) ∂P) < ε

def phaseIncrement (u : Axis d → ℝ) (B : Axis d → ℝ → Ω → ℝ) (s t : ℝ) (w : Ω) :=
  ∑ i, u i * (B i t w - B i s w)

namespace Experiment
variable [NeZero d] (E : Experiment d)

def brown (i : Axis d) (t : ℝ) (w : Records d) :=
  oriented (fun a => E.noise a t w) i

theorem brown_meas (i : Axis d) (t : ℝ) : Measurable (E.brown i t) := by
  cases i with
  | inl i => exact measurable_const.mul (E.noise_meas _ _)
  | inr p => exact measurable_const.mul ((E.noise_meas _ _).sub (E.noise_meas _ _))

theorem brown_zero : ∀ᵐ w ∂E.P, ∀ i, E.brown i 0 w = 0 := by
  filter_upwards [ae_all_iff.mpr E.noise_zero] with w hw i
  cases i <;> simp [brown,oriented,hw]

theorem brown_cont (hc : E.ContinuousPaths) (i : Axis d) (w : Records d) :
    ContinuousOn (fun t => E.brown i t w) (Ici 0) := by
  have hn (a : Channel d) : ContinuousOn (fun t => E.noise a t w) (Ici 0) :=
    (continuous_apply (0 : Fin d)).comp_continuousOn (hc (meter a) w)
  cases i with
  | inl i => exact continuousOn_const.mul (hn _)
  | inr p => exact continuousOn_const.mul ((hn _).sub (hn _))

theorem phaseIncrement_eq (u : Axis d → ℝ) (s t : ℝ) (w : Records d) :
    phaseIncrement u E.brown s t w = signalPhase (load u) s t (E.obs w) := by
  rw [signalPhase,load_eval]
  simp only [oriented_sub,phaseIncrement,brown,noise]

theorem joint_char {G : Records d → ℝ} (hg : Cylinder G) (hk : Known s G)
    {C : ℝ} (hC : ∀ r, ‖G r‖ ≤ C) (hs : 0 ≤ s) (hst : s ≤ t) (u : Axis d → ℝ) :
    (∫ w, G (E.obs w) * Real.cos (phaseIncrement u E.brown s t w) ∂E.P) =
      (∫ w, G (E.obs w) ∂E.P) * Real.exp (-(t-s)/2 * ∑ i, u i ^ 2) ∧
    (∫ w, G (E.obs w) * Real.sin (phaseIncrement u E.brown s t w) ∂E.P) = 0 := by
  simp_rw [E.phaseIncrement_eq]
  rw [E.cos_increment hg hk hC hs hst,load_norm,E.sin_increment hg hk hC hs hst]
  exact ⟨by congr 2; ring,rfl⟩

theorem sum_eq (M : Model d) (h : Represents M.sys K) (π : ℕ → ℝ) (N : ℕ) (w : Records d) :
    leftSum M π N (E.obs w) =
    itoSum M.sys.drift K E.brown (E.path M) (fun _ => M.start) π N w := by
  unfold leftSum itoSum
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold stepIntegral itoStep
  rw [h.apply]
  simp only [oriented_sub,brown,path,noise]

theorem solves (hc : E.ContinuousPaths) (M : Model d) (ha : M.sys.Affine)
    (h : Represents M.sys K) :
    IntegralEquation E.P M.sys.drift K E.brown (E.path M) (fun _ => M.start) := by
  refine ⟨E.initial M,E.path_meas M,hc M,fun T ht ε he => ?_⟩
  simpa only [E.sum_eq M h] using E.left_converges ha ht he

end Experiment

end
end Landau.Velocity.Walk
