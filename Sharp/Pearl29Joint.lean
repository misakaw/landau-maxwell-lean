module
public import Sharp.Pearl29Polar
public import Sharp.Pearl29Prior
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
/-- Data on a single latent probability space. The only requirements
on the sequence itself are ordinary mixed moments and the upper signed
test on the second output. No convergence of scores is assumed. -/
structure Joint (R : ℕ → Packet d) (J : ∀ i, Fin (R i).size → Mat d)
    (k : Fin d) (D₀ : ℝ) where
  Ω : Type
  [meas : MeasurableSpace Ω]
  π : Measure Ω
  μ : Measure (Space d)
  ν : Measure (Space d)
  rotated : Ω → Space d
  original : Ω → Space d
  p : Space d → ℝ
  w : Space d → ℝ
  prob : IsProbabilityMeasure μ
  prob' : IsProbabilityMeasure ν
  moment : Chime.Moments μ
  moment' : Chime.Moments ν
  tail : Lyre.Light μ
  tail' : Lyre.Light ν
  left : MeasurePreserving rotated π μ
  right : MeasurePreserving original π ν
  mixed : Mixed R J π rotated original
  before : Before R J ν p
  mem : MemLp p 2 ν
  ibp : FineScore π rotated (p ∘ original) k
  predict : MemLp w 2 μ
  loss : (∫ u, (p (original u)-w (rotated u))^2 ∂π) ≤ D₀

theorem Joint.ordinary (h : Joint R J k D₀)
    (hb : ∀ᶠ i in atTop, Sway.Proper (R i).w (R i).Q ∧ Chime.Moments (R i).prob) :
    Chime.Converges (fun i => (R i).prob) h.μ := by
  let _ := h.meas
  exact h.mixed.ordinary h.left h.moment hb

def Method (d : ℕ) : Prop :=
  Lyre.Determinate d ∧ ∀ (R : ℕ → Packet d) (μ : Measure (Space d)),
    IsProbabilityMeasure μ → Chime.Moments μ → Lyre.Light μ →
    Chime.Converges (fun i => (R i).prob) μ →
    (∀ᶠ i in atTop, IsProbabilityMeasure (R i).prob ∧ Chime.Moments (R i).prob) →
    Weak R μ

theorem Joint.upper (h : Joint R J k D₀) (hd : 2 ≤ d) (hc : Method d)
    (hL : 0 ≤ L) (hb : Vane.Caps R k 1 L)
    (ho : Chime.Converges (fun i => (R i).prob) h.μ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, (R i).cost k ≤ Real.sqrt (L*D₀)+ε := by
  let _ := h.meas
  let _ := h.prob
  let _ := h.prob'
  have hw := hc.2 _ _ h.prob h.moment h.tail ho hb.basic
  exact (h.mixed.compare h.before h.right h.mem h.moment' hL hb).upper hd hc.1
    h.moment h.tail h.moment' h.tail' hL hb ho hw h.left h.right h.mem h.ibp
    h.predict h.loss ε he

#print axioms Joint.upper

end Pearl
end
end Landau.Sharp
