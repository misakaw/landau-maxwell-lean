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
    {T : α → ℝ} {P : α → Space d} {v : Space d}

theorem Along.variance (h : Along ρ l μ) (hT : Tendsto T l (𝓝 t)) (i : Fin d) :
    Tendsto (fun a => clockVar (ρ a) (T a) i) l (𝓝 (clockVar μ t i)) :=
  (h.temp hT i).sub ((((hT.const_mul (-2)).rexp).pow 2).mul (h.diag i))

theorem Along.projection (hd : 2 ≤ d) (h : Along ρ l μ)
    (hT : Tendsto T l (𝓝 t)) (ht : 0 < t) (i : Fin d) :
    Tendsto (fun a => coef (ρ a) (T a) (Axial.timeX (T a)) i)
      l (𝓝 (coef μ t (Axial.timeX t) i)) := by
  have hh : Tendsto (fun a => clockVarHalf (ρ a) (T a) i) l (𝓝 (clockVarHalf μ t i)) :=
    (((tendsto_const_nhds.sub (h.temp hT i)).const_mul _).div_const _).add
      (((((hT.const_mul (-2)).rexp).pow 2).const_mul 2).mul (h.diag i))
  exact ((clock hT).mul hh).div (h.variance hT i) (clockVar_pos hd h.limit ht i).ne'

theorem Along.floor_limit (hd : 2 ≤ d) (h : Along ρ l μ) (hT : Tendsto T l (𝓝 t))
    (ht : 0 < t) (i : Fin d) :
    Tendsto (fun a => floorCost (ρ a) (T a) (Axial.timeX (T a)) i)
      l (𝓝 (floorCost μ t (Axial.timeX t) i)) :=
  (((h.projection hd hT ht i).pow 2).mul (h.variance hT i)).add
    ((((clock hT).pow 2).const_mul 4).mul
      ((((hT.const_mul (-2)).rexp).pow 2).mul (h.diag i)))

theorem Along.info_limit (hd : 2 ≤ d) (h : Along ρ l μ)
    (hT : Tendsto T l (𝓝 t)) (ht : 0 < t) (i : Fin d) :
    Tendsto (fun a => chordInfo (ρ a) 0 ((d:ℝ)/order d) (T a) i)
      l (𝓝 (chordInfo μ 0 ((d:ℝ)/order d) t i)) := by
  let : NeZero d := ⟨by omega⟩
  have hδ : MinDiffusion μ 0 := ⟨le_rfl,zero_le_one,h.limit.diffusivity_nonneg hd⟩
  obtain ⟨hh,hu,hc⟩ := chord_top hd h.limit hδ
  have hb := Chord.standard_band hd h.limit hδ hh hu hc ht i
  have hi := hb.minimum
  have hl := hb.width
  have hj : 0 < bandClock d ((d:ℝ)/order d) t := by linarith
  have hB (r : ℝ) : Tendsto (fun a => bandClock d r (T a)) l (𝓝 (bandClock d r t)) := by
    have h' : Continuous (bandClock d r) := by unfold bandClock fisherClock thermalFactor; fun_prop
    exact (h'.tendsto _).comp hT
  have hS : Continuous (fun s => scale s) := by unfold scale; fun_prop
  have hA : Continuous (Chord.angularWidth d) := by unfold Chord.angularWidth thermalFactor; fun_prop
  have ha := ((hS.tendsto _).comp hT).add (((hA.tendsto _).comp hT).mul ((h.diff i).sub_const 1))
  exact (((hB 0).add (hB _)).sub ha).div ((hB 0).mul (hB _)) (mul_pos hi hj).ne'

def invoice (μ : Measure (Space d)) (t : ℝ) (p P : Space d) :=
  price μ t (Axial.timeX t) p P (chordInfo μ 0 ((d:ℝ)/order d) t)

theorem Along.invoice_limit (hd : 2 ≤ d) (h : Along ρ l μ) (hT : Tendsto T l (𝓝 t))
    (ht : 0 < t) (p : Space d) (hv : ∀ i, Tendsto (fun a => P a i) l (𝓝 (v i))) :
    Tendsto (fun a => invoice (ρ a) (T a) p (P a)) l (𝓝 (invoice μ t p v)) := by
  unfold invoice price
  refine tendsto_finsetSum _ fun i _ => ?_
  have h₁ := tendsto_const_nhds (x:=(1:ℝ)) |>.div (h.variance hT i)
    (clockVar_pos hd h.limit ht i).ne'
  exact ((h.projection hd hT ht i).const_mul 2).add (((hv i).const_mul (p i)).add
    (((h.info_limit hd hT ht i).sub h₁).const_mul (1/p i)))

#print axioms Along.invoice_limit

end Vicinity

end Dual

end
end Landau.Sharp
