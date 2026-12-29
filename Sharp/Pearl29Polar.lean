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
theorem shifted {A : Packet d} (h : Sway.Proper A.w A.Q)
    (J : Fin A.size → Mat d) (hz : Poly n z) (c : ℝ) :
    mismatch A J z (fun _ => c) = ∫ y, (z y-c)^2 ∂A.prob :=
  Seed.mixture_law (P:=A) (F:=observe A) h (fun i =>
    (show Stage.Ready _ from Or.inr (h.spd i)).wick _) ((hz.sub (Poly.const n c)).pow 2)

theorem polar (hm : Chime.Moments μ) (hz : Poly n z) :
    (∫ y, z y ∂μ) = ((∫ y, (z y-(-1))^2 ∂μ)-(∫ y, (z y-1)^2 ∂μ))/4 := by
  rw [← integral_sub (hm ((hz.sub (Poly.const n (-1))).pow 2))
    (hm ((hz.sub (Poly.const n 1)).pow 2)),
    show (fun y => (z y-(-1))^2-(z y-1)^2) = fun y => 4*z y from
      funext fun y => by ring,integral_const_mul]
  ring

theorem Mixed.ordinary (hh : Mixed R J π Y U) (hy : MeasurePreserving Y π μ)
    (hm : Chime.Moments μ)
    (h : ∀ᶠ i in atTop, Sway.Proper (R i).w (R i).Q ∧ Chime.Moments (R i).prob) :
    Chime.Converges (fun i => (R i).prob) μ := by
  intro n z hz
  have hs (c : ℝ) : Tendsto (fun i => ∫ y, (z y-c)^2 ∂(R i).prob) atTop
      (𝓝 (∫ y, (z y-c)^2 ∂μ)) := by
    have he : (∫ y, (z y-c)^2 ∂μ) = ∫ u, (z (Y u)-c)^2 ∂π := by
      have ha := (hm ((hz.sub (Poly.const n c)).pow 2)).aestronglyMeasurable
      rw [← hy.map_eq] at ha ⊢
      exact integral_map hy.measurable.aemeasurable ha
    rw [he]
    exact (hh hz (Poly.const 0 c)).congr' (h.mono fun i hp => shifted hp.1 (J i) hz c)
  rw [polar hm hz]
  exact (((hs (-1)).sub (hs 1)).div_const 4).congr' (h.mono fun _ hp => (polar hp.2 hz).symm)

#print axioms Mixed.ordinary

end Pearl
end
end Landau.Sharp
