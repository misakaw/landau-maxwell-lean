module
public import Sharp.Residual28Estimate
public import Sharp.Early28Barrier
public import Sharp.Early28Rent
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Early
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T : ℝ}

variable {A B : ℝ}

def due (μ₀ : Measure (Space 3)) (k : Fin 3) (s : ℝ) :=
  penalty Clock.basic (heat (diffusivity μ₀ k)) μ₀ k s

def fee (δ A B T : ℝ) := 21/40*δ*(B+T*A)

theorem compare (hn : Standard μ₀)
    (hk : ∀ m, Velocity.diagonal μ₀ m ≤ Velocity.diagonal μ₀ k)
    (hd : ∀ m, 0 < diffusivity μ₀ m) (he : diffusivity μ₀ k ≤ 1/100)
    (ht : 0 < T) (hT : T ≤ 1/100) (ha : 0 < A) (hb : 0 < B)
    (hf : ∀ s ∈ Ioc 0 T, Fits k T s (due μ₀ k s)) :
    Comparison Clock.basic (heat (diffusivity μ₀ k)) μ₀ k (axis k A B) T
      (poly k T) (speed k T) (fee (diffusivity μ₀ k) A B T) := by
  have h3 : 2 ≤ 3 := by decide
  have hp := axis_pos k ha hb
  have hr := Clock.valid_basic T
  refine ⟨initial_of_positive h3 hn ht.le hr (valid _ _ _ _ (axis k A B)) hd,
    poly_zero _ _,fun i s _ => (diff k T s i).continuousAt.continuousWithinAt,
    fun s _ i => diff k T s i,fun s hs => ?_⟩
  have hl : Turn.Level k (evolve (axis k A B) T s) := by
    intro i j hi hj
    rw [evolve,evolve,axis_level k A B i j hi hj]
  have hsum := weighted hs hT (hf s hs) (evolve_pos h3 hp hs.2) hl
  apply add_le_of_nonpos_of_le hsum
  have hc := Turn.exposure h3 hn hk hp (fun _ hi => weight_eq hi A B T)
    (fun i hi => show axis k A B i = B by simp [axis,hi]) hs.1.le
  rw [axis_mean,show order 3 = 2 by norm_num [order],show ((3:ℕ):ℝ) = 3 by norm_num] at hc
  exact hc.trans (exposure_small hs (by linarith) ha hb (hd k).le he)

#print axioms compare

end Early

end Dual

end
end Landau.Sharp
