module
public import Sharp.ChordConcentration
public import Sharp.ChordUniform
public import Sharp.ChordMesh
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

variable [NeZero d] {c : ℝ → ℝ} {B : ℝ}

theorem energy_L2_limit (hd : 2 ≤ d) (ht : 0 < t)
    (hc : ∀ t, 0 ≤ t → 0 ≤ c t ∧ c t ≤ 2) (p : Space d) :
    Tendsto (fun n => paths d (n+1) (fun w => (energyOf (scalar c) (mesh t n) w p -
      integrated 2 c (mesh t n) (n+1)*r2 p)^2)) refineNat (𝓝 0) := by
  let C := (smallCoeff d t * (Real.exp (gainRate d*t)*r2 p))^2
  have hl : Tendsto (fun n => t*mesh t n*C) refineNat (𝓝 0) := by
    simpa using ((mesh_limit t).const_mul t).mul_const C
  apply squeeze_zero' _ _ hl
  · refine Eventually.of_forall fun n => ?_
    exact ((paths d (n+1)).const 0).symm.le.trans
      ((paths d (n+1)).mono fun _ => sq_nonneg _)
  filter_upwards [(mesh_limit t).eventually_le_const
    (show (0:ℝ) < 1/2 by norm_num)] with n hn
  have hh := mesh_pos ht n
  refine (concentration hd hh.le hn hc (full_mesh t n).le p).trans ?_
  have he : errorSq d t (mesh t n) (n+1) p =
      t*mesh t n*((smallCoeff d t)^2*((gain d (mesh t n)^(n+1)*r2 p)^2)) := by
    unfold errorSq
    linear_combination (smallCoeff d t)^2 * mesh t n *
        ((gain d (mesh t n)^(n+1)*r2 p)^2) * full_mesh t n
  rw [he]
  unfold C
  rw [mul_pow (smallCoeff d t)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ?_ (mul_le_mul_of_nonneg_right (mesh_gain hd ht n) (r2_nonneg p)) 2)
    (sq_nonneg _)) (by positivity)
  exact mul_nonneg (pow_nonneg (zero_le_one.trans (gain_ge hd hh.le)) _) (r2_nonneg _)

theorem energy_abs_limit (hd : 2 ≤ d) (ht : 0 < t)
    (hc : ∀ t, 0 ≤ t → 0 ≤ c t ∧ c t ≤ 2)
    (hi : Tendsto (fun n => integrated 2 c (mesh t n) (n+1)) refineNat (𝓝 B))
    (p : Space d) :
    Tendsto (fun n => paths d (n+1) (fun w =>
      |energyOf (scalar c) (mesh t n) w p - B*r2 p|)) refineNat (𝓝 0) := by
  have hl := (energy_L2_limit hd ht hc p).sqrt.add
    (((hi.mul_const (r2 p)).sub_const (B*r2 p)).abs)
  rw [Real.sqrt_zero,sub_self,abs_zero,add_zero] at hl
  apply squeeze_zero' _ _ hl
  · refine Eventually.of_forall fun n => ?_
    exact ((paths d (n+1)).const 0).symm.le.trans
      ((paths d (n+1)).mono fun _ => abs_nonneg _)
  refine Eventually.of_forall fun n => ?_
  let A := paths d (n+1)
  let F := fun w => energyOf (scalar c) (mesh t n) w p
  let v := integrated 2 c (mesh t n) (n+1)*r2 p
  refine (A.mono fun w => abs_sub_le (F w) v (B*r2 p)).trans ?_
  rw [Avg.add,Avg.const]
  refine add_le_add ?_ le_rfl
  have hs := A.square (fun w => |F w-v|)
  simp only [sq_abs] at hs
  exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hs)

theorem energy_limit (hd : 2 ≤ d) (ht : 0 < t)
    (hc : ∀ t, 0 ≤ t → 0 ≤ c t ∧ c t ≤ 2)
    (hi : Tendsto (fun n => integrated 2 c (mesh t n) (n+1)) refineNat (𝓝 B))
    {P : ℕ → History d → Space d} {H : ℝ} (hP : ∀ n w i, |P n w i| ≤ H) :
    Tendsto (fun n => paths d (n+1) (fun w =>
      energyOf (scalar c) (mesh t n) w (P n w) - B*r2 (P n w))) refineNat (𝓝 0) := by
  refine arbitrary_projection (A := fun n => paths d (n+1))
    (F := fun n w x => energyOf (scalar c) (mesh t n) w x - B*r2 x)
    (fun n w => ?_) (energy_abs_limit hd ht hc hi) hP
  simpa only [neg_mul,sub_eq_add_neg] using
    (QForm.energy (scalar c) (mesh t n) w).add (QForm.radius.scalar (-B))

#print axioms energy_limit

end Chord

end
end Landau.Sharp
