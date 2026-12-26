module
public import Sharp.GreenIntegral
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def kernelPair (f g : ℝ → ℝ) : ℝ :=
  ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, f s * g t * pinKernel s t

theorem kernelPair_cont {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun s => ∫ t in (0:ℝ)..1, f s * g t * pinKernel s t) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry pinKernel
  fun_prop

variable {ι : Type*} [Fintype ι]

theorem kernelPair_sum {U : ι → ℝ → ℝ} (hu : ∀ i, Continuous (U i)) (c : ι → ℝ) :
    let F := fun t => ∑ i, c i * U i t
    kernelPair F F = ∑ i, ∑ j, c i * c j * kernelPair (U i) (U j) := by
  intro F
  let G := fun i j s t => U i s * U j t * pinKernel s t
  have he (s t : ℝ) : F s * F t * pinKernel s t =
      ∑ i, ∑ j, c i * c j * G i j s t := by
    simp only [F, Finset.sum_mul]
    simp only [Finset.mul_sum, Finset.sum_mul, G]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  let H := fun i j s => ∫ t in (0:ℝ)..1, G i j s t
  have hg (i j : ι) (s : ℝ) : Continuous (fun t => c i * c j * G i j s t) := by
    unfold G pinKernel
    fun_prop
  have hh (i j : ι) : Continuous (fun s => c i * c j * H i j s) :=
    continuous_const.mul (kernelPair_cont (hu i) (hu j))
  have hl (s : ℝ) : (∫ t in (0:ℝ)..1, F s * F t * pinKernel s t) =
      ∑ i, ∑ j, c i * c j * H i j s := by
    simp_rw [he]
    rw [intervalIntegral.integral_finsetSum (fun i _ =>
      (continuous_finsetSum _ (fun j _ => hg i j s)).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun j _ => (hg i j s).intervalIntegrable _ _)]
    exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
  unfold kernelPair
  simp_rw [hl]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum _ (fun j _ => hh i j)).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hh i j).intervalIntegrable _ _)]
  exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _

theorem kernelPair_diag [DecidableEq ι] {U : ι → ℝ → ℝ} (hu : ∀ i, Continuous (U i))
    (hd : ∀ i j, kernelPair (U i) (U j) = if i = j then 1 else 0) (c : ι → ℝ) :
    let F := fun t => ∑ i, c i * U i t
    kernelPair F F = ∑ i, (c i)^2 := by
  intro F
  rw [show kernelPair F F = _ from kernelPair_sum hu c]
  simp [hd, sq]

end
end Landau.Sharp
