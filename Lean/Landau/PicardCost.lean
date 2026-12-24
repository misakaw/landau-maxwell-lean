module

public import Landau.PicardRule
public import Landau.WeightedSums

@[expose] public section

/-! The one-step L² stability estimate used to compare solutions.
The finite-partition isometry is isolated here to separate its
probabilistic proof from the deterministic iteration. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
  {μ : Measure (Space d)} {z : Space d} {π : ℕ → ℝ} {N : ℕ} {r T a c : ℝ}
  {U V : ℕ → Ω → Space d}

def StepIsometry (P : Measure Ω) (F : Filtration ℝ m) (B : Axis d → ℝ → Ω → ℝ) : Prop :=
  ∀ (π : ℕ → ℝ) (N : ℕ), Monotone π → 0 ≤ π 0 →
    ∀ H : ℕ → Axis d → Ω → Space d,
    (∀ i < N, ∀ j, Measurable[F (π i)] (H i j) ∧ Square P (H i j)) →
    let S := fun w => ∑ i ∈ Finset.range N, ∑ j,
      (B j (π (i+1)) w - B j (π i) w) • H i j w
    Square P S ∧ (∫ w, r2 (S w) ∂P) =
      ∑ i ∈ Finset.range N, (π (i+1)-π i) * ∑ j, ∫ w, r2 (H i j w) ∂P

def combinedCost (d : ℕ) (T : ℝ) :=
  2 * ((1+T)^2 * 4 + (Fintype.card (Axis d) : ℝ) * spinCost d)

theorem combinedCost_nonneg (d : ℕ) (T : ℝ) : 0 ≤ combinedCost d T := by
  have := spinCost_nonneg d
  unfold combinedCost
  positivity

variable [NeZero d]

theorem Motion.noise_error (X : Motion P μ z)
    (hi : StepIsometry P X.info X.noise) (hp : Partition π N t r)
    (hu : ∀ i < N, Measurable[X.info (π i)] (U i))
    (hv : ∀ i < N, Measurable[X.info (π i)] (V i))
    (he : ∀ i < N, SquareBound P (fun w => U i w - V i w) (a*Real.exp (c*π i))) :
    SquareBound P (fun w => ∑ i ∈ Finset.range N, ∑ j,
      (X.noise j (π (i+1)) w - X.noise j (π i) w) •
        (physicalK μ j (π i) (U i w) - physicalK μ j (π i) (V i w)))
      ((Fintype.card (Axis d) : ℝ) * spinCost d * a * expSum π N c) := by
  let H i j w := physicalK μ j (π i) (U i w) - physicalK μ j (π i) (V i w)
  have hH (i) (h : i < N) (j : Axis d) :
      SquareBound P (H i j) (spinCost d * (a*Real.exp (c*π i))) :=
    (he i h).noise ((hu i h).mono (X.info.le _) le_rfl)
      ((hv i h).mono (X.info.le _) le_rfl) μ j _
  have hm (i) (h : i < N) (j : Axis d) : Measurable[X.info (π i)] (H i j) := by
    have hk := ((physical_rep μ).cont j (π i)).measurable
    exact (hk.comp (hu i h)).sub (hk.comp (hv i h))
  have hh := hi π N hp.mono hp.start.ge H fun i h j => ⟨hm i h j,(hH i h j).square⟩
  refine ⟨hh.1,hh.2.trans_le ?_⟩
  rw [expSum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i h => ?_
  have hδ := sub_nonneg.mpr (hp.mono i.le_succ)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (s := Finset.univ) fun j _ => (hH i (Finset.mem_range.mp h) j).bound) hδ).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

variable [IsProbabilityMeasure P]

theorem Motion.sketch_error (X : Motion P μ z)
    (hi : StepIsometry P X.info X.noise) (hp : Partition π N t r) (ht : t ≤ T)
    (hu : ∀ i < N, Measurable[X.info (π i)] (U i))
    (hv : ∀ i < N, Measurable[X.info (π i)] (V i))
    (he : ∀ i < N, SquareBound P (fun w => U i w - V i w) (a*Real.exp (c*π i))) :
    SquareBound P (fun w => sketch μ z π N X.noise U w - sketch μ z π N X.noise V w)
      (combinedCost d T * a * expSum π N c) := by
  have hd := hp.weighted_square ht (Y := fun i w => drag (U i w) - drag (V i w))
    (A := fun i => 4 * (a*Real.exp (c*π i))) (fun i h => (he i h).drag)
  have hn := X.noise_error hi hp hu hv he
  simp only [sketch_sub]
  apply (hd.add hn).mono
  have heq : (∑ i ∈ Finset.range N, (π (i+1)-π i) * (4*(a*Real.exp (c*π i)))) =
      4*a*expSum π N c := by
    rw [expSum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [heq,combinedCost]
  exact le_of_eq (by ring)

end
end Landau.Velocity.Walk
