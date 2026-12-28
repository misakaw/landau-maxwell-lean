module
public import Sharp.Vicinity28Cost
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

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

namespace Vicinity

open Turn

variable {α : Type*} {l : Filter α} {ρ : α → Measure (Space d)}
    {S T : α → ℝ} {k : Fin d}

theorem Along.provision_zero (hd : 2 ≤ d) (h : Along ρ l μ) (hk : AxialData μ k)
    (p : Space d) (ht : Tendsto S l (𝓝 t)) (hT : Tendsto T l (𝓝 b))
    (hi : i ≠ k) (hj : j ≠ k) :
    Tendsto (fun a => provision (ρ a) p (T a) (Velocity.diagonal (ρ a)) i j (S a))
      l (𝓝 0) := by
  have he : diffusivity μ i = diffusivity μ j := by
    rw [diffusivity,diffusivity,hk.cold h.limit hi,hk.cold h.limit hj]
  have h₁ : 0 < diffusivity μ i := by
    rw [diffusivity,hk.cold h.limit hi,sub_zero]
    exact div_pos (by exact_mod_cast (show 0 < d by omega)) (order_pos hd)
  have hh := (((weights p hT (tendsto_const_nhds (x:=0)) i).mul (h.diag j)).add
    ((weights p hT (tendsto_const_nhds (x:=0)) j).mul (h.diag i))).add
      (ht.mul (((((h.diff i).sub (h.diff j)).pow 2).const_mul (2*(p j + avg p))).div
        (h.diff i) h₁.ne'))
  simpa only [hk.cold h.limit hi,hk.cold h.limit hj,he,mul_zero,sub_self,
    zero_pow (by decide : 2 ≠ 0),zero_div,add_zero,provision,supplement,Pi.div_apply] using hh

theorem Along.adjustment_zero (hd : 2 ≤ d) (h : Along ρ l μ) (hk : AxialData μ k)
    (p : Space d) (ht : Tendsto S l (𝓝 t)) (hT : Tendsto T l (𝓝 b)) :
    Tendsto (fun a => adjustment (ρ a) k p (T a) (S a)) l (𝓝 0) := by
  have hh (i j : Fin d) : Tendsto (fun a => missing k i j *
      ((Axial.r (Axial.timeX (S a))/2)^2 *
      provision (ρ a) p (T a) (Velocity.diagonal (ρ a)) i j (S a))) l (𝓝 0) := by
    by_cases h₀ : missing k i j = 0
    · simp only [h₀,zero_mul]
      exact tendsto_const_nhds
    obtain ⟨hi,hj,_⟩ := indices h₀
    simpa only [mul_zero] using ((((speed ht).div_const 2).pow 2).mul
      (h.provision_zero hd hk p ht hT hi hj)).const_mul (missing k i j)
  have ha := (tendsto_finsetSum Finset.univ (fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => hh i j)).const_mul (1/order d)
  simpa only [Finset.sum_const_zero,mul_zero,adjustment,extra] using ha

theorem Along.difference (hd : 2 ≤ d) (h : Along ρ l μ) (hk : AxialData μ k)
    (p : Space d) (ht : Tendsto S l (𝓝 t)) (hs : ∀ᶠ a in l, 0 < S a)
    (hT : Tendsto T l (𝓝 b)) :
    Tendsto (fun a => due (ρ a) k p (T a) (S a) - mainCost μ k p (T a) (S a)) l (𝓝 0) := by
  have hh := ((h.cost (k:=k) hd p ht hs hT).add
    (h.adjustment_zero hd hk p ht hT)).sub ((constant h.limit).cost (k:=k) hd p ht hs hT)
  rw [add_zero,sub_self] at hh
  exact hh

#print axioms Along.difference

end Vicinity

end Dual

end
end Landau.Sharp
