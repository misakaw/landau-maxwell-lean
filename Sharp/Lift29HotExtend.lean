module
public import Sharp.Lift29HotLimit
public import Sharp.Lift29HotStable
public import Landau.GraphRiesz
public import Landau.Root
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

open scoped RealInnerProductSpace

def integrableSquare (μ : Measure (Space d)) : Submodule ℝ (Scalar d) where
  carrier := {f | MemLp f 2 μ}
  zero_mem' := MemLp.zero
  add_mem' := fun hf hg => MemLp.add hf hg
  smul_mem' := fun c _ hf => MemLp.const_smul hf c

def toSquare (μ : Measure (Space d)) : integrableSquare μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun p := MemLp.toLp p.val p.property
  map_add' f g := MemLp.toLp_add f.property g.property
  map_smul' c f := MemLp.toLp_const_smul c f.property

theorem squareMap (μ : Measure (Space d)) :
    ∃ R : Scalar d →ₗ[ℝ] Lp ℝ 2 μ, ∀ f, ∀ hf : MemLp f 2 μ, R f = hf.toLp f := by
  obtain ⟨π,hπ⟩ := retract (integrableSquare μ)
  refine ⟨(toSquare μ).comp π,fun f hf => ?_⟩
  let p : integrableSquare μ := ⟨f,hf⟩
  change toSquare μ (π p.val) = _
  rw [hπ]
  rfl

def polynomialSpace (d : ℕ) : Submodule ℝ (Scalar d) where
  carrier := {f | ∃ n, Poly n f}
  zero_mem' := ⟨0,Poly.const 0 0⟩
  add_mem' := by
    rintro f g ⟨n,hf⟩ ⟨m,hg⟩
    exact ⟨max n m,(hf.mono (le_max_left _ _)).add (hg.mono (le_max_right _ _))⟩
  smul_mem' := by
    rintro a _ ⟨n,hf⟩
    exact ⟨n,hf.smul a⟩

/-- The signed functional need not initially be defined analytically off
the polynomial space. Its restriction admits an L² representation. -/
theorem extend {W : Form d} (hw : Capacity μ W r)
    (hl : ∀ {n : ℕ} {f : Scalar d}, Poly n f → MemLp f 2 μ) :
    ∃ V : Form d, Represented V μ ∧ ∀ {n : ℕ} {f : Scalar d}, Poly n f → V f = W f := by
  obtain ⟨R,hR⟩ := squareMap μ
  let P := polynomialSpace d
  let A := R.comp P.subtype
  let B := W.comp P.subtype
  have hb (p : P) : 2*B p - ‖A p‖^2 ≤ r := by
    obtain ⟨n,hf⟩ := (show ∃ n, Poly n p.val from p.property)
    have hh := hw (hf.smul (-1)) 1 one_pos
    rw [form_mul] at hh
    simp only [neg_one_mul,neg_sq,div_one,one_mul] at hh
    change 2*W p.val - ‖R p.val‖^2 ≤ r
    rw [hR _ (hl hf),toLp_norm_sq]
    linarith only [hh]
  obtain ⟨v,hv⟩ := dual_representation A B hb
  let E := InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) v
  refine ⟨E.toLinearMap.comp R,⟨E,?_⟩,?_⟩
  · intro f hf
    change E (R f) = _
    rw [hR f hf]
  intro n f hf
  exact (hv ⟨f,n,hf⟩).symm

#print axioms extend

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
