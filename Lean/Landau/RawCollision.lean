module

public import Landau.Weak

@[expose] public section

/-! Collision integrals of mass, momentum and the covariance tests. -/

namespace Landau.Velocity
open MeasureTheory Set
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000

variable {d : ℕ} {m : Measure (Space d)}

theorem collision_one (m : Measure (Space d)) : collision m (fun _ => 1) = 0 := by
  have he (k : Fin d) : D k (fun _ : Space d => 1) = (fun _ => 0) := funext (fun x => D_const k x 1)
  simp only [collision,collisionKernel,he,D_const,mul_zero,Finset.sum_const_zero,sub_zero,integral_zero]

theorem kernel_coord (i : Fin d) (x y : Space d) :
    collisionKernel (fun z => z i) x y = -2*(x i-y i) := by
  have he (k : Fin d) : D k (fun z : Space d => z i) =
      (fun _ => if k = i then 1 else 0) := funext (fun z => D_coord k i z)
  simp [collisionKernel,he,D_const]

theorem collision_coord [IsFiniteMeasure m] (h : SecondMoments m) (i : Fin d) :
    collision m (fun x => x i) = 0 := by
  have ho : Mean m (mass m) (fun _ => 1) :=
    ⟨integrable_const _,by simp [mass]⟩
  have hi : Mean m (firstMoment m i) (fun x => x i) :=
    ⟨(h.velocity i).integrable (by norm_num),rfl⟩
  have hh := ((hi.product ho).sub (ho.product hi)).scale (-2)
  have he : -2*(firstMoment m i * mass m - mass m * firstMoment m i) = 0 := by ring
  have hm := hh.congr
    (g := fun z : Space d × Space d => collisionKernel (fun x => x i) z.1 z.2)
    (fun z => by rw [kernel_coord,one_mul,mul_one])
  exact hm.value.trans he

theorem kernel_pair (i j : Fin d) (x y : Space d) :
    collisionKernel (fun v => v i * v j) x y =
      2 * tensor (x-y) i j - 2*((x i-y i)*x j + x i*(x j-y j)) := by
  have hf (l : Fin d) : D l (fun v : Space d => v i*v j) = fun z =>
      (if l = i then 1 else 0 : ℝ)*z j + z i*(if l = j then 1 else 0 : ℝ) := by
    funext z
    rw [D_mul l z (contDiff_apply ℝ (fun _ : Fin d => ℝ) i)
      (contDiff_apply ℝ (fun _ : Fin d => ℝ) j),D_coord,D_coord]
  have hs (k l : Fin d) : D k (D l (fun v => v i * v j)) x =
      (if l = i then 1 else 0 : ℝ) * (if k = j then 1 else 0 : ℝ) +
      (if k = i then 1 else 0 : ℝ) * (if l = j then 1 else 0 : ℝ) := by
    rw [hf]
    simp (disch := fun_prop) only [D_add,D_mul,D_const,D_coord]
    ring
  have he : tensor (x-y) j i = tensor (x-y) i j := by
    simp only [tensor,eq_comm (a := j) (b := i),mul_comm ((x-y) j) ((x-y) i)]
  simp only [collisionKernel,hs]
  simp only [hf,mul_add,Finset.sum_add_distrib]
  simp [ite_mul,mul_ite,he]
  ring

section
variable [IsProbabilityMeasure m] (h : SecondMoments m) (hc : ∀ i, firstMoment m i = 0)
include h hc

theorem mean_pair_delta (i j : Fin d) : Mean (m.prod m) (2*rawMoment m i j)
    (fun z => (z.1 i-z.2 i) * (z.1 j-z.2 j)) := by
  have ho := Mean.const (μ := m) 1
  have h₁ := (h.mean_raw i j).product ho
  have h₂ := ho.product (h.mean_raw i j)
  have h₃ := (h.mean_coord i).product (h.mean_coord j)
  have h₄ := (h.mean_coord j).product (h.mean_coord i)
  have hh := ((h₁.add h₂).sub h₃).sub h₄
  simp only [hc,zero_mul,sub_zero,mul_one,one_mul,← two_mul] at hh
  exact hh.congr fun z => by ring

theorem mean_pair_dist : Mean (m.prod m) (2 * ∑ k, diagonal m k)
    (fun z => r2 (z.1-z.2)) := by
  have hh := Mean.univ fun i => mean_pair_delta h hc i i
  simp only [r2,diagonal,Pi.sub_apply,pow_two,Finset.mul_sum]
  exact hh

theorem mean_pair_tensor (i j : Fin d) :
    Mean (m.prod m) ((2*(if i = j then ∑ k, diagonal m k else 0) - 2*rawMoment m i j)/order d)
      (fun z => tensor (z.1-z.2) i j) := by
  have hi : Mean (m.prod m) (2*(if i = j then ∑ k, diagonal m k else 0))
      (fun z => if i = j then r2 (z.1-z.2) else 0) := by
    by_cases hij : i = j
    · simp only [ite_eq_left hij]
      exact mean_pair_dist h hc
    · simp only [ite_eq_right hij,mul_zero]
      exact Mean.const _
  exact (hi.sub (mean_pair_delta h hc i j)).div _

theorem mean_pair_drift (i j : Fin d) :
    Mean (m.prod m) (2*rawMoment m i j)
      (fun z => (z.1 i-z.2 i)*z.1 j + z.1 i*(z.1 j-z.2 j)) := by
  have h₁ := (h.mean_raw i j).product (Mean.const (μ := m) 1)
  have h₂ := (h.mean_coord i).product (h.mean_coord j)
  have h₃ := (h.mean_coord j).product (h.mean_coord i)
  have hh := ((h₁.scale 2).sub h₂).sub h₃
  simp only [hc,zero_mul,sub_zero,mul_one] at hh
  exact hh.congr fun z => by ring

theorem collision_pair (hd : 2 ≤ d) (i j : Fin d) : collision m (fun x => x i * x j) =
    (4 / order d) * ((if i = j then ∑ k, diagonal m k else 0) - (d:ℝ)*rawMoment m i j) := by
  have hm := ((mean_pair_tensor h hc i j).scale 2).sub ((mean_pair_drift h hc i j).scale 2)
  have he : 2*((2*(if i = j then ∑ k, diagonal m k else 0) - 2*rawMoment m i j)/order d) -
      2*(2*rawMoment m i j) =
      (4 / order d) * ((if i = j then ∑ k, diagonal m k else 0) - (d:ℝ)*rawMoment m i j) := by
    have ho := order_pos hd
    field_simp
    unfold order
    ring
  have hh := hm.congr (g := fun z : Space d × Space d =>
    collisionKernel (fun x => x i * x j) z.1 z.2)
    (fun z => (kernel_pair i j z.1 z.2).symm)
  exact hh.value.trans he

end
end
end Landau.Velocity
