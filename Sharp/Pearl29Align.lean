module
public import Sharp.Pearl29Distance
public import Sharp.Pearl29Best
public import Sharp.Pearl29Latent
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Pearl
variable {d : ℕ}

open Landau.Velocity.LocalLimit Landau.Velocity.Atom Landau.Angular Landau.Sharp.Dual
open Glide
variable {k : Fin d} {n : ℕ} {g f z p q w : Space d → ℝ}
  {F P : ℕ → Space d → ℝ} {R : ℕ → Packet d} {μ : Measure (Space d)}
  {a b t u c r s L M K B : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω} {Y : Ω → Space d}
  {V Z : Ω → ℝ}
variable {U : Ω → Space d} {ν : Measure (Space d)} {m : ℕ} {D₀ : ℝ}

/-- The oriented action is compared to tests on a second observation.
Only an upper bound on the unrotated signed functional is used here. -/
def Compared (R : ℕ → Packet d) (π : Measure Ω) (Y U : Ω → Space d)
    (p : Space d → ℝ) (L : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃n z m f⦄, Poly (d:=d) n z → Poly m f →
    ∀ ε, 0 < ε → ∀ᶠ i in atTop, (R i).signed z ≤
      Real.sqrt L*err π (z ∘ Y) (f ∘ U) + C*err π (p ∘ U) (f ∘ U) + ε

def FineScore (π : Measure Ω) (Y : Ω → Space d) (Z : Ω → ℝ) (k : Fin d) :=
  ∀ ⦃n f⦄, Poly (d:=d) n f →
    (∫ u, Z u*f (Y u) ∂π) = -(∫ u, D k f (Y u) ∂π)

theorem Projects.score (h : Projects π μ Y Z q) (hm : Chime.Moments μ)
    (hs : FineScore π Y Z k) : Score μ k q := by
  refine ⟨h.mem,?_⟩
  intro n f hf
  rw [h.pair (Lyre.poly_lp hm hf),hs hf]
  have hh := (hm (hf.dx k)).aestronglyMeasurable
  rw [← h.map.map_eq] at hh ⊢
  exact congrArg Neg.neg (integral_map h.map.measurable.aemeasurable hh).symm

theorem close_three (hy : MeasurePreserving Y π μ)
    (hq : MemLp q 2 μ) (hz : MemLp z 2 μ)
    (hp : MemLp V 2 π) (hf : MemLp Z 2 π)
    (ha : err μ q z ≤ a) (hb : err π V (q ∘ Y) ≤ b) (hc : err π V Z ≤ c) :
    err π (z ∘ Y) Z ≤ a+b+c := by
  have hu := hz.comp_measurePreserving hy
  have hv := hq.comp_measurePreserving hy
  have hh : err π (z ∘ Y) (q ∘ Y) ≤ a := by rw [err_comm,err_map hy hq hz]; exact ha
  rw [err_comm π V (q ∘ Y)] at hb
  exact (err_triangle hu hp hf).trans
    (add_le_add ((err_triangle hu hv hp).trans (add_le_add hh hb)) hc)

theorem near [IsProbabilityMeasure ν] (hc : Lyre.Determinate d)
    (hm : Chime.Moments ν) (ht : Lyre.Light ν)
    (hu : MeasurePreserving U π ν) (hp : MemLp p 2 ν) (ha : 0 < a) :
    ∃ m f, Poly m f ∧ err π (p ∘ U) (f ∘ U) ≤ a := by
  obtain ⟨m,f,hf,hl,he,_⟩ := Lyre.approximate hc hm ht hp 0 (sq_pos_of_pos ha)
  refine ⟨m,f,hf,?_⟩
  rw [err_map hu hp hl]
  exact err_le (by rwa [← norm_difference hp hl]) ha.le

#print axioms Projects.score
#print axioms near

end Pearl
end
end Landau.Sharp
