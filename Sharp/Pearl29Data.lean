module
public import Sharp.Pearl29Mixed
public import Sharp.Pearl29Orient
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
open Flex (Mat)
variable {J : ∀ i : ℕ, Fin (R i).size → Mat d}

/-- Ordinary joint second moments of *polynomial tests* on the two
outputs. This includes ordinary polynomial moments by polarization. -/
def Mixed (R : ℕ → Packet d) (J : ∀ i : ℕ, Fin (R i).size → Mat d) (π : Measure Ω)
    (Y U : Ω → Space d) : Prop :=
  ∀ ⦃n z m f⦄, Poly (d:=d) n z → Poly m f →
    Tendsto (fun i => mismatch (R i) (J i) z f) atTop
      (𝓝 (∫ u, (z (Y u)-f (U u))^2 ∂π))

/-- In the term multiplied by the signed motion the only tests we
have to identify are those on the output with its cold turns undone. -/
def Before (R : ℕ → Packet d) (J : ∀ i : ℕ, Fin (R i).size → Mat d)
    (ν : Measure (Space d)) (p : Space d → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃m f⦄, Poly (d:=d) m f →
    ∀ ε, 0 < ε → ∀ᶠ i in atTop, prior (R i) (J i) f ≤ C*err ν p f + ε

theorem Mixed.compare (hh : Mixed R J π Y U) (hi : Before R J ν p)
    (hu : MeasurePreserving U π ν) (hp : MemLp p 2 ν) (hm : Chime.Moments ν)
    (hL : 0 ≤ L) (hb : Vane.Caps R k c L) : Compared R π Y U p L := by
  obtain ⟨C,hC,hd⟩ := hi
  obtain ⟨B,hb⟩ := hb
  refine ⟨C,hC,?_⟩
  intro n z m f hz hf ε he
  have ht : Tendsto (fun i => Real.sqrt (L*mismatch (R i) (J i) z f)) atTop
      (𝓝 (Real.sqrt L*err π (z ∘ Y) (f ∘ U))) := by
    rw [err,← Real.sqrt_mul hL]
    exact ((hh hz hf).const_mul L).sqrt
  have ha := half_pos he
  filter_upwards [hb,hd hf (ε/2) ha,ht.eventually
    (gt_mem_nhds (lt_add_of_pos_right _ ha))] with i h h₁ h₂
  have h₀ := Real.le_sqrt_of_sq_le (mismatch_bound h (J i) hz hf)
  rw [err_map hu hp (Lyre.poly_lp hm hf)]
  linarith only [h₀,h₁,h₂]

#print axioms Mixed.compare

end Pearl
end
end Landau.Sharp
