module
public import Sharp.Pearl29Data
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
/-- A polynomial limit tested against any square-integrable latent
motion suffices. The sign is only needed against the finer score. -/
theorem before_of_sign (hu : MeasurePreserving U π ν) (hm : Chime.Moments ν)
    (hp : MemLp p 2 ν) (hv : MemLp V 2 π) (hs : (∫ u, V u*p (U u) ∂π) ≤ 0)
    (ht : ∀ ⦃m f⦄, Poly (d:=d) m f →
      Tendsto (fun i => prior (R i) (J i) f) atTop (𝓝 (∫ u, V u*f (U u) ∂π))) :
    Before R J ν p := by
  let C := ∫ u, V u^2 ∂π
  have hc : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  refine ⟨Real.sqrt C,Real.sqrt_nonneg _,?_⟩
  intro m f hf ε he
  have hb := Real.le_sqrt_of_sq_le (observed_pair hu hp (Lyre.poly_lp hm hf) hv)
  rw [Real.sqrt_mul hc] at hb
  have h₀ : (∫ u, V u*f (U u) ∂π) ≤ Real.sqrt C*err ν p f :=
    by unfold err;linarith only [hs,hb]
  exact (ht hf).eventually (ge_mem_nhds (h₀.trans_lt (lt_add_of_pos_right _ he)))

#print axioms before_of_sign

end Pearl
end
end Landau.Sharp
