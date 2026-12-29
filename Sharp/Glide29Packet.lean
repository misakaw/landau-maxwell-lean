module
public import Sharp.Sway29Error
public import Sharp.Glide29Action
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Glide
variable {d : ℕ}

open Landau.Velocity.LocalLimit
variable {f g a p q : Space d → ℝ} {c h t K : ℝ} {k : Fin d}
variable {z : Space d → ℝ} {r s L M C A : ℝ}
variable {F P : ℕ → Space d → ℝ}
open Landau.Velocity.Atom Landau.Velocity.Walk

/-- The number of components is part of a packet, so successive
approximations may have different numbers of paths. -/
structure Packet (d : ℕ) where
  size : ℕ
  w : Fin size → ℝ
  Q : Fin size → Flex.Mat d
  Y : Fin size → Space d
  H : Fin size → ℝ

namespace Packet

variable (b : Packet d)

def density := Sway.law b.w b.Q b.Y
def score (k : Fin d) := Sway.axialScore b.w b.Q b.Y k
def prob := Sway.observed b.w b.Q b.Y
def signed (z : Space d → ℝ) := Sway.joint b.w b.Q b.Y b.H z
def cost (k : Fin d) := Sway.action b.w b.Q b.Y (Sway.aim k b.H)

structure Bounded (c L : ℝ) : Prop where
  proper : Sway.Proper b.w b.Q
  inv : ∀ i j, (b.Q i)⁻¹ j j ≤ c
  motion : ∑ i, b.w i*(b.H i)^2 ≤ L

variable {b}

theorem Bounded.regular (h : b.Bounded c L) (k : Fin d) :
    Regular k b.density (b.score k) c (3*c^2) :=
  h.proper.score_regular b.Y (fun i => h.inv i k)

theorem Bounded.bv (h : b.Bounded c L) :
    BVBound b.density (1+c) := h.proper.bv b.Y h.inv

theorem Bounded.meas (h : b.Bounded c L) (k : Fin d) (hz : Continuous z) :
    AEStronglyMeasurable (loss b.density (b.score k) z) := by
  have hs : Continuous (fun x => b.score k x-z x) :=
    (h.proper.score_smooth b.Y k).continuous.sub hz
  exact ((h.proper.smooth b.Y).continuous.mul (hs.pow 2)).aestronglyMeasurable

theorem Bounded.error (h : b.Bounded c L) (hz : Continuous z)
    (hm : Bound (quad b.density z) M)
    (he : Bound (loss b.density (b.score k) z) r) :
    (b.cost k-b.signed z)^2 ≤ L*r := h.proper.action_error h.motion hz hm he

theorem Bounded.fourth (h : b.Bounded c L)
    (hi : Integrable (fun x => z x ^ 4) b.prob)
    (he : (∫ x, z x^4 ∂b.prob) ≤ M) : Bound (quad b.density z) M := by
  have hd := h.proper.dens b.Y
  exact ⟨hd.integrable_iff.mp hi,(hd.integral_formula _).ge.trans he⟩

end Packet

#print axioms Packet.Bounded.error
#print axioms Packet.Bounded.regular

end Glide
end
end Landau.Sharp
