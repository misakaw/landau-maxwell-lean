module
public import Sharp.LatticeFlow29Law
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace LatticeFlow

variable {Ω ι σ : Type} {f g h : Ω → ℝ} {t : ℝ}
variable [Fintype ι] [Fintype σ] {Y : Motion Ω σ} {x : ι → Ω}
  {V : Submodule ℝ (Ω → ℝ)} {W : ℝ → ι → ℝ} {x₀ : Ω}

variable {F : ℝ → Ω → ℝ}

theorem Law.deriv (l : Law V Y x₀ x W) (ht : t ∈ Icc (0:ℝ) 1)
    (hf : f ∈ V) (hg : Generates Y t f g) :
    HasDerivAt (fun s => avg x W s f) (avg x W t g) t := by
  obtain ⟨v,hv,h⟩ := l.rate t ht
  rw [← h hf hg]
  exact HasDerivAt.fun_sum (A:=fun i s => W s i*f (x i))
    fun i _ => (hasDerivAt_pi.mp hv i).mul_const _

theorem Law.move (l : Law V Y x₀ x W) (ht : t ∈ Icc (0:ℝ) 1)
    (hf : F t ∈ V) (hg : Generates Y t (F t) g)
    (hd : ∀ y, HasDerivAt (fun s => F s y) (h y) t) :
    HasDerivAt (fun s => avg x W s (F s)) (avg x W t (fun y => g y + h y)) t := by
  obtain ⟨v,hv,hv'⟩ := l.rate t ht
  have hr := HasDerivAt.fun_sum (u:=Finset.univ) (A:=fun i s => W s i*F s (x i))
    fun i _ => (hasDerivAt_pi.mp hv i).mul (hd (x i))
  rw [Finset.sum_add_distrib,hv' hf hg] at hr
  simpa only [avg,mul_add,Finset.sum_add_distrib] using hr

theorem Law.continuous (l : Law V Y x₀ x W)
    (hF : ∀ y, Continuous (fun s => F s y)) :
    Continuous (fun s => avg x W s (F s)) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i |>.comp l.path).mul (hF (x i))

theorem avg_linear {κ : Type} [Fintype κ] (A : κ → ℝ) (B : κ → Ω → ℝ) :
    avg x W t (fun y => ∑ k, A k*B k y) = ∑ k, A k*avg x W t (B k) := by
  simp only [avg,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem avg_action {κ : Type} [Fintype κ] (A : Loom.Table κ) (B : Ω → Loom.Row κ) :
    (fun k => avg x W t (fun y => Loom.action A (B y) k)) =
      Loom.action A (fun k => avg x W t (fun y => B y k)) := by
  funext k
  simp only [Loom.action_eq,Loom.applyTo]
  exact avg_linear _ (fun j y => B y j)

#print axioms Law.move
#print axioms avg_action

end LatticeFlow
end
end Landau.Sharp
