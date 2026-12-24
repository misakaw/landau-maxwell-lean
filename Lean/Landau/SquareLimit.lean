module

public import Landau.DriftControl

@[expose] public section

/-! Square-integrable vectors, and the passage from estimates on the
mean squared error to a unique Itô integral. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X Y Z : Ω → Space d} {a b T : ℝ}

def Square (P : Measure Ω) (X : Ω → Space d) : Prop :=
  ∀ i, MemLp (fun w => X w i) 2 P

theorem Square.int (h : Square P X) : Integrable (fun w => r2 (X w)) P :=
  integrable_finsetSum _ fun i _ => (h i).integrable_sq

theorem square_of_int (hm : Measurable X) (h : Integrable (fun w => r2 (X w)) P) :
    Square P X := by
  intro i
  apply (memLp_two_iff_integrable_sq ((measurable_pi_apply i).comp hm).aestronglyMeasurable).mpr
  refine h.mono' (((measurable_pi_apply i).comp hm).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact coord_sq _ _

theorem Square.const [IsFiniteMeasure P] (z : Space d) : Square P (fun _ => z) :=
  fun i => memLp_const (z i)

theorem Square.add (h : Square P X) (k : Square P Y) : Square P (fun w => X w + Y w) :=
  fun i => (h i).add (k i)

theorem Square.sub (h : Square P X) (k : Square P Y) : Square P (fun w => X w - Y w) :=
  fun i => (h i).sub (k i)

theorem Square.smul (h : Square P X) (c : ℝ) : Square P (fun w => c • X w) :=
  fun i => (h i).const_mul c

theorem Square.ae (h : Square P X) (he : X =ᵐ[P] Y) : Square P Y :=
  fun i => (h i).ae_eq (he.mono fun _ hx => congrFun hx i)

theorem Square.finSum [IsFiniteMeasure P] {ι : Type} (s : Finset ι) {Y : ι → Ω → Space d}
    (h : ∀ i ∈ s, Square P (Y i)) : Square P (fun w => ∑ i ∈ s, Y i w) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Square.const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

def Small (P : Measure Ω) (X : Ω → Space d) (ε : ℝ) : Prop :=
  Integrable (fun w => r2 (X w)) P ∧ (∫ w, r2 (X w) ∂P) < ε

theorem Small.sub (hx : Small P X a) (hy : Small P Y b) (hm : Measurable X)
    (hn : Measurable Y) : Small P (fun w => X w - Y w) (2*(a+b)) := by
  have hz := ((square_of_int hm hx.1).sub (square_of_int hn hy.1)).int
  refine ⟨hz,(integral_mono hz ((hx.1.add hy.1).const_mul 2)
    (fun w => r2_diff (X w) (Y w))).trans_lt ?_⟩
  rw [integral_const_mul]
  change 2 * (∫ w, r2 (X w) + r2 (Y w) ∂P) < _
  rw [integral_add hx.1 hy.1]
  exact mul_lt_mul_of_pos_left (add_lt_add hx.2 hy.2) (by norm_num)

abbrev Sums (d : ℕ) (Ω : Type) := (ℕ → ℝ) → ℕ → Ω → Space d

def MeanSquareLimit (P : Measure Ω) (T : ℝ) (Q : Sums d Ω) (X : Ω → Space d) : Prop :=
  ∀ ε > 0, ∃ r > 0, ∀ (π : ℕ → ℝ) (N : ℕ), Partition π N T r →
    Small P (fun w => X w - Q π N w) ε

variable {Q R : Sums d Ω}

theorem MeanSquareLimit.sub (h : MeanSquareLimit P T Q X) (k : MeanSquareLimit P T R Y)
    (hx : Measurable X) (hy : Measurable Y) (hq : ∀ π N, Measurable (Q π N))
    (hr : ∀ π N, Measurable (R π N)) :
    MeanSquareLimit P T (fun π N w => Q π N w - R π N w) (fun w => X w - Y w) := by
  intro ε he
  obtain ⟨r,hu,hh⟩ := h (ε/4) (by positivity)
  obtain ⟨s,hv,hk⟩ := k (ε/4) (by positivity)
  refine ⟨min r s,lt_min hu hv,fun π N hp => ?_⟩
  have ha := (hh π N (hp.enlarge (min_le_left _ _))).sub
    (hk π N (hp.enlarge (min_le_right _ _))) (hx.sub (hq _ _)) (hy.sub (hr _ _))
  rw [show 2*(ε/4+ε/4) = ε by ring] at ha
  simpa only [sub_sub_sub_comm (X _) (Q _ _ _)] using ha

theorem MeanSquareLimit.unique (h : MeanSquareLimit P T Q X) (k : MeanSquareLimit P T Q Y)
    (ht : 0 ≤ T) (hx : Measurable X) (hy : Measurable Y) (hq : ∀ π N, Measurable (Q π N)) :
    X =ᵐ[P] Y := by
  have hu (ε : ℝ) (he : 0 < ε) : Small P (fun w => X w - Y w) ε := by
    obtain ⟨r,hr,hu⟩ := h.sub k hx hy hq hq ε he
    obtain ⟨π,N,hp⟩ := partition_exists ht hr
    simpa using hu π N hp
  exact ae_eq_of_r2 (hu 1 zero_lt_one).1
    (le_of_forall_gt_imp_ge_of_dense fun ε he => (hu ε he).2.le)

end
end Landau.Velocity.Walk
