module
public import Sharp.ShiftFrame28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom

/-- Values of a scalar function and its first two derivatives. -/
structure Jet where
  val : ℝ
  first : ℝ
  second : ℝ

namespace Jet

def Regular (f : ℝ → Jet) : Prop :=
  ∀ s, HasDerivAt (fun z => (f z).val) (f s).first s ∧
    HasDerivAt (fun z => (f z).first) (f s).second s

def product (u v : Jet) : Jet where
  val := u.val*v.val
  first := u.first*v.val + u.val*v.first
  second := u.second*v.val + 2*u.first*v.first + u.val*v.second

def quotient (u p : Jet) : Jet :=
  let b := u.val/p.val
  let c := (u.first - b*p.first)/p.val
  ⟨b,c,(u.second - 2*c*p.first - b*p.second)/p.val⟩

def pair (u v p : Jet) := (u.product v).quotient p

variable {u v p : ℝ → Jet}

theorem Regular.product (hu : Regular u) (hv : Regular v) :
    Regular (fun z => (u z).product (v z)) := by
  intro z
  refine ⟨(hu z).1.mul (hv z).1,?_⟩
  apply ((((hu z).2.mul (hv z).1).add ((hu z).1.mul (hv z).2))).congr_deriv
  dsimp only [Jet.product]
  ring

theorem Regular.quotient (hu : Regular u) (hp : Regular p) (h : ∀ z, 0 < (p z).val) :
    Regular (fun z => (u z).quotient (p z)) := by
  intro z
  have hne := (h z).ne'
  have hb : HasDerivAt (fun a => ((u a).quotient (p a)).val)
      ((u z).quotient (p z)).first z := by
    apply ((hu z).1.div (hp z).1 hne).congr_deriv
    dsimp only [Jet.quotient]
    field_simp
  refine ⟨hb,?_⟩
  apply (((hu z).2.sub (hb.mul (hp z).2)).div (hp z).1 hne).congr_deriv
  dsimp only [Jet.quotient,Pi.mul_apply,Pi.sub_apply]
  field_simp
  ring

theorem Regular.pair (hu : Regular u) (hv : Regular v) (hp : Regular p)
    (h : ∀ z, 0 < (p z).val) :
    Regular (fun z => (u z).pair (v z) (p z)) :=
  (hu.product hv).quotient hp h

end Jet

#print axioms Jet.Regular.pair

end Shift

end
end Landau.Sharp
