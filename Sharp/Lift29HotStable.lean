module
public import Sharp.Lift29HotEquation
public import Mathlib.LinearAlgebra.Basis.VectorSpace
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat
namespace Hot
open Turn
variable {d n m : ℕ} {x z M p : Space d} {f g : Scalar d} {i j k : Fin d}
  {ν : Curve d} {μ : Measure (Space d)} {t s a b T r P l c v u : ℝ}

/-- No value on a non-test function is used in the moment equations. -/
theorem retract {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Submodule ℝ E) :
    ∃ π : E →ₗ[ℝ] S, ∀ p : S, π (p:E) = p := by
  obtain ⟨π,hπ⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  exact ⟨π,fun p => LinearMap.congr_fun hπ p⟩

def convergent : Submodule ℝ (ℕ → ℝ) where
  carrier := {f | ∃ x, Tendsto f atTop (𝓝 x)}
  zero_mem' := ⟨0,tendsto_const_nhds⟩
  add_mem' := by
    rintro _ _ ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,ha.add hb⟩
  smul_mem' := by
    rintro a _ ⟨b,hb⟩
    exact ⟨a*b,hb.const_mul a⟩

def takeLimit : convergent →ₗ[ℝ] ℝ where
  toFun p := Classical.choose (show ∃ x, Tendsto p.val atTop (𝓝 x) from p.property)
  map_add' p q := tendsto_nhds_unique (Classical.choose_spec (p+q).property)
    ((Classical.choose_spec p.property).add (Classical.choose_spec q.property))
  map_smul' c p := tendsto_nhds_unique (Classical.choose_spec (c • p).property)
    ((Classical.choose_spec p.property).const_mul c)

/-- A linear extension of the eventual value. Only sequences which are
literally constant from some finite degree on are evaluated below. -/
theorem stable_value : ∃ L : (ℕ → ℝ) →ₗ[ℝ] ℝ,
    ∀ (f : ℕ → ℝ) (a : ℝ), (∀ᶠ n in atTop, f n = a) → L f = a := by
  obtain ⟨π,hπ⟩ := retract convergent
  refine ⟨takeLimit.comp π,?_⟩
  intro f x hf
  have ht : Tendsto f atTop (𝓝 x) := tendsto_const_nhds.congr' (EventuallyEq.symm hf)
  let p : convergent := ⟨f,x,ht⟩
  change takeLimit (π p.val) = x
  rw [hπ]
  exact tendsto_nhds_unique (Classical.choose_spec p.property) ht

def collect (L : (ℕ → ℝ) →ₗ[ℝ] ℝ) (W : ℕ → Form d) : Form d where
  toFun f := L (fun n => W n f)
  map_add' f g := by
    simp only [map_add]
    exact map_add L (fun n => W n f) (fun n => W n g)
  map_smul' c f := by
    simp only [map_smul]
    exact map_smul L c (fun n => W n f)

#print axioms stable_value

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
