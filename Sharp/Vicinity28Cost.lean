module
public import Sharp.Vicinity28Temp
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

variable {α : Type*} {l : Filter α} {ρ : α → Measure (Space d)}
    {S T : α → ℝ} {k : Fin d}

theorem Along.tariff_limit (hd : 2 ≤ d) (h : Along ρ l μ)
    (ht : Tendsto S l (𝓝 t)) (hs : ∀ᶠ a in l, 0 < S a) (L : Fin d → Space d) (i : Fin d) :
    Tendsto (fun a => tariff (ρ a) L (S a) i) l (𝓝 (tariff μ L t i)) := by
  have hn : Tendsto (fun a => driftRate (prescribed (ρ a) (S a)) (order d) i) l
      (𝓝 (driftRate (prescribed μ t) (order d) i)) :=
    ((tendsto_const_nhds.sub (h.matrix ht i)).const_mul _).div_const _
  have hm := heat_limit (speed ht) (h.matrix ht i) (clock ht) hn (by
    filter_upwards [hs] with a ha
    exact ⟨(Axial.timeX_pos ha).le,clock_le hd (h.std a) ha.le i⟩)
  have hu := tendsto_finsetSum Finset.univ fun j _ => (h.temp ht j).const_mul ((L j i)^2)
  have hv := tendsto_finsetSum Finset.univ fun j _ => (h.change ht j).const_mul (L j i)
  exact (hm.add ((((speed ht).pow 2).const_mul (1/order d)).div_const 2 |>.mul hu)).add
    ((((clock ht).const_mul 2).mul (speed ht)).mul
      ((hv.const_mul (1/order d)).sub ((h.change ht i).const_mul (drift L i))))

def mainCost (μ : Measure (Space d)) (k : Fin d) (p : Space d) (T s : ℝ) :=
  (track μ (star k) p T).charge s (clockTemp μ s)

theorem mainCost_eq (μ : Measure (Space d)) (k : Fin d) (p : Space d) (T s : ℝ) :
    mainCost μ k p T s = ∑ i, evolve p T s i * tariff μ (star k) s i := by
  rw [mainCost,Scheme.charge,bill_levy]
  rfl

theorem Along.cost (hd : 2 ≤ d) (h : Along ρ l μ) (p : Space d)
    (ht : Tendsto S l (𝓝 t)) (hs : ∀ᶠ a in l, 0 < S a) (hT : Tendsto T l (𝓝 b)) :
    Tendsto (fun a => mainCost (ρ a) k p (T a) (S a)) l (𝓝 (mainCost μ k p b t)) := by
  simp only [mainCost_eq]
  exact tendsto_finsetSum _ fun i _ =>
    (weights p hT ht i).mul (h.tariff_limit hd ht hs _ i)

#print axioms Along.cost

end Vicinity

end Dual

end
end Landau.Sharp
