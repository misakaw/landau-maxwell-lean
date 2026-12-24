module

public import Landau.LimitingFields

@[expose] public section

/-! The nondegenerate limiting SDE has constant coefficients. All its
left sums telescope, so the value is the indicated linear image of
the drivers, also when the mesh bound is arbitrarily small. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


theorem partition_exists {r : ℝ} (ht : 0 ≤ t) (hr : 0 < r) :
    ∃ (π : ℕ → ℝ) (N : ℕ), Partition π N t r := by
  obtain ⟨N,hN⟩ := exists_nat_gt (t/r)
  have hnp : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  refine ⟨fun i => (i:ℝ)*(t/N),N,by simp,mul_div_cancel₀ _ hnp.ne',?_,?_⟩
  · exact fun i j hij => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)
  · intro i _
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_sub_cancel_left]
    exact (div_le_iff₀' hnp).mpr ((div_lt_iff₀ hr).mp hN).le

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem ae_eq_of_r2 {X Y : Ω → Space d}
    (hi : Integrable (fun w => r2 (X w - Y w)) P)
    (hz : (∫ w, r2 (X w - Y w) ∂P) ≤ 0) : X =ᵐ[P] Y := by
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ => r2_nonneg _) hi).mp
    (le_antisymm hz (integral_nonneg fun _ => r2_nonneg _))
  filter_upwards [ha] with w hw
  ext i
  exact sub_eq_zero.mp ((sq_nonpos_iff _).mp ((coord_sq (X w - Y w) i).trans_eq hw))

variable {π : ℕ → ℝ} {T r : ℝ} {N : ℕ} {B : Axis d → ℝ → Ω → ℝ}
  {V : ℝ → Ω → Space d} {A : Axis d → Space d}

omit [MeasurableSpace Ω] in
theorem constant_sum (hp : Partition π N T r) (w : Ω) :
    itoSum (fun _ => 0) (fun a _ _ => A a) B V (fun _ => 0) π N w =
      ∑ a, (B a T w - B a 0 w) • A a := by
  simp only [itoSum,itoStep,smul_zero,zero_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_smul,Finset.sum_range_sub (fun i => B a (π i) w),hp.endpt,hp.start]

theorem IntegralEquation.constant
    (h : IntegralEquation P (fun _ => 0) (fun a _ _ => A a) B V (fun _ => 0))
    (ht : 0 ≤ t) :
    V t =ᵐ[P] fun w => ∑ a, (B a t w - B a 0 w) • A a := by
  have hh (ε : ℝ) (he : 0 < ε) :
      Integrable (fun w => r2 (V t w - ∑ a, (B a t w - B a 0 w) • A a)) P ∧
      (∫ w, r2 (V t w - ∑ a, (B a t w - B a 0 w) • A a) ∂P) < ε := by
    obtain ⟨r,hr,hπ⟩ := h.limit t ht ε he
    obtain ⟨π,N,hp⟩ := partition_exists ht hr
    simpa only [constant_sum hp] using hπ π N hp
  exact ae_eq_of_r2 (hh 1 zero_lt_one).1
    (le_of_forall_gt_imp_ge_of_dense fun ε he => (hh ε he).2.le)

end
end Landau.Velocity.Walk

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

variable {ι : Type*} [Fintype ι]


variable [NeZero d] {E : Experiment d} {A : Cloud ι d}

theorem Cloud.linear_limit (hc : E.ContinuousPaths) (hs : Standard A.start) (hd : 2 ≤ d)
    (hl : ¬ Collinear ℝ (Set.range A.z)) (i : ι) (ht : 0 ≤ t) :
    E.path (localModel A.start (A.z i) 0) t =ᵐ[E.P] fun w =>
      ∑ a, (E.brown a t w - E.brown a 0 w) • physicalK A.start a 0 (A.z i) :=
  IntegralEquation.constant (Cloud.frozen_sde hc hs hd hl i) ht

end
end Landau.Velocity.Atom
