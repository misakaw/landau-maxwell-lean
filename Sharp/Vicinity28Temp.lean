module
public import Sharp.Vicinity28Heat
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

variable {α : Type*} {l : Filter α}
    {ρ : α → Measure (Space d)} {S T : α → ℝ}

structure Along (ρ : α → Measure (Space d)) (l : Filter α) (μ : Measure (Space d)) : Prop where
  std : ∀ a, Standard (ρ a)
  limit : Standard μ
  diag : ∀ i, Tendsto (fun a => Velocity.diagonal (ρ a) i) l (𝓝 (Velocity.diagonal μ i))

theorem constant (hs : Standard μ) : Along (fun _ => μ) l μ :=
  ⟨fun _ => hs,hs,fun _ => tendsto_const_nhds⟩

theorem Along.comp {β : Type*} {m : Filter β} {φ : β → α}
    (h : Along ρ l μ) (hφ : Tendsto φ m l) : Along (ρ ∘ φ) m μ :=
  ⟨fun _ => h.std _,h.limit,fun i => (h.diag i).comp hφ⟩

theorem Along.diff (h : Along ρ l μ) (i : Fin d) :
    Tendsto (fun a => diffusivity (ρ a) i) l (𝓝 (diffusivity μ i)) :=
  (tendsto_const_nhds.sub (h.diag i)).div_const _

theorem factor (d : ℕ) (ht : Tendsto S l (𝓝 t)) :
    Tendsto (fun a => thermalFactor d (S a)) l (𝓝 (thermalFactor d t)) :=
  (ht.const_mul _).rexp

theorem clock (ht : Tendsto S l (𝓝 t)) :
    Tendsto (fun a => Axial.timeX (S a)) l (𝓝 (Axial.timeX t)) :=
  (Axial.timeX_deriv t).continuousAt.tendsto.comp ht

theorem speed (ht : Tendsto S l (𝓝 t)) :
    Tendsto (fun a => Axial.r (Axial.timeX (S a))) l (𝓝 (Axial.r (Axial.timeX t))) :=
  tendsto_const_nhds.sub (clock ht)

theorem Along.matrix (h : Along ρ l μ) (ht : Tendsto S l (𝓝 t)) (i : Fin d) :
    Tendsto (fun a => prescribed (ρ a) (S a) i) l (𝓝 (prescribed μ t i)) :=
  tendsto_const_nhds.add ((factor d ht).mul ((h.diff i).sub_const _))

theorem Along.temp (h : Along ρ l μ) (ht : Tendsto S l (𝓝 t)) (i : Fin d) :
    Tendsto (fun a => clockTemp (ρ a) (S a) i) l (𝓝 (clockTemp μ t i)) :=
  tendsto_const_nhds.add ((factor d ht).mul ((h.diag i).sub_const _))

theorem Along.change (h : Along ρ l μ) (ht : Tendsto S l (𝓝 t)) (i : Fin d) :
    Tendsto (fun a => changeRate (prescribed (ρ a) (S a)) (clockTemp (ρ a) (S a)) i)
      l (𝓝 (changeRate (prescribed μ t) (clockTemp μ t) i)) := by
  have hh := tendsto_finsetSum Finset.univ (fun j _ => h.temp ht j)
  exact ((h.matrix ht i).sub ((h.temp ht i).const_mul _)).add
    ((hh.sub (h.temp ht i)).const_mul _)

theorem weights (p : Space d) (ht : Tendsto T l (𝓝 t)) (hs : Tendsto S l (𝓝 s))
    (i : Fin d) : Tendsto (fun a => evolve p (T a) (S a) i) l (𝓝 (evolve p t s i)) :=
  (((hs.sub ht).const_mul _).rexp.const_mul _).add
    (((hs.sub ht).const_mul _).rexp.const_mul _)

#print axioms Along.change

end Vicinity

end Dual

end
end Landau.Sharp
