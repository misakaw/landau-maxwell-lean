module
public import Sharp.TiltMixed28Estimate
public import Sharp.TiltMixed28Pass
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace TiltMixed

open Landau.Dynamics Landau.Velocity.Atom

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}


open PlaneBox PlaneHeat

variable {x y J : ℝ} {u v f : ℕ → ℝ} {L : ℕ → Test → ℝ} {M : Test → ℝ}

/-- The finite expectations may vary with the two mean-value
points. The projection coefficient may be chosen after taking
a converging subsequence of these points. -/
theorem estimate_limit (hs : Strip (1-x) x y) (hy : 0 < y) (hb : 0 ≤ b)
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 b))
    (hm : Tendsto L atTop (𝓝 M)) (ht : Targets (1-x) x y M)
    (he : ∀ᶠ i in atTop, Estimate (u i) y (v i) (f i) (L i)) :
    Above f (rate x*Real.sqrt y) := by
  let c := 1/volumeC (1-x) x y
  let F := fun z : ℝ × ℝ × (Test → ℝ) =>
    y*combine (1-z.1) z.1 y (Real.sqrt y) z.2.1 c z.2.2
  have ha : floorH (1-x) y ≠ 0 := (signs hs).2.1.ne'
  have hd : chordD (1-x) x y ≠ 0 := (signs hs).2.2.2.ne'
  have hc : ContinuousAt F (x,b,M) := by
    unfold F combine chordD floorH band amp
    fun_prop (disch := first | exact ha | exact hd | exact pow_ne_zero 2 ha | exact pow_ne_zero 2 hd)
  have hf := hc.tendsto.comp (hu.prodMk_nhds (hv.prodMk_nhds hm))
  apply scaled_limit hy (Z:=fun i => F (u i,v i,L i))
  · filter_upwards [he] with i hi
    exact hi c
  apply (above_of_tendsto hf).mono (Eventually.of_forall fun _ => le_rfl)
  exact (mul_le_mul_of_nonneg_left (ht.allowance hs hb (Real.sqrt_nonneg y)) hy.le).trans_eq (by ring)

def Converges (L : ℕ → ℝ → Test → ℝ) (a x y : ℝ) : Prop :=
  ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ (u : ℕ → ℝ) (r : ℝ),
    (∀ n, u n ∈ Ioo a x) → r ∈ Icc a x → Tendsto u atTop (𝓝 r) →
    ∃ M, Tendsto (fun n => L (φ n) (u n)) atTop (𝓝 M) ∧ Targets (1-r) r y M

theorem at_points (ha : 0 ≤ a) (hx : x ≤ 3/25) (hy : y ∈ Ioc (0:ℝ) (3/5))
    (hb : 0 ≤ b) {K : ℕ → ℝ → ℝ → ℝ} {L : ℕ → ℝ → Test → ℝ} (hl : Converges L a x y)
    (he : ∀ n, ∀ u ∈ Ioo a x, ∀ v ∈ Ioo b 1, Estimate u y v (K n u v) (L n u)) :
    AtPoints K a x b y := by
  intro φ hφ u v r s hur hvs hr hs hu hv
  obtain ⟨M,hm,ht⟩ := hl φ hφ u r hur hr hu
  have hsr : Strip (1-r) r y := ⟨rfl,⟨ha.trans hr.1,hr.2.trans hx⟩,hy.1.le,hy.2⟩
  exact estimate_limit hsr hy.1 (hb.trans hs.1) hu hv hm ht
    (Eventually.of_forall fun n => he (φ n) _ (hur n) _ (hvs n))

theorem from_moments (ha : 0 ≤ a) (hx : x ≤ 3/25) (hy : y ∈ Ioc (0:ℝ) (3/5))
    (hb : 0 ≤ b) {F G K : ℕ → ℝ → ℝ → ℝ} {L : ℕ → ℝ → Test → ℝ}
    (hd : ∀ n, Derivatives (F n) (G n) (K n) a x b)
    (hj : Tendsto (fun n => increment (F n) a x b) atTop (𝓝 J))
    (hl : Converges L a x y)
    (he : ∀ n, ∀ u ∈ Ioo a x, ∀ v ∈ Ioo b 1, Estimate u y v (K n u v) (L n u)) :
    Approximation a x b y J :=
  ⟨F,G,K,hd,hj,at_points ha hx hy hb hl he⟩

#print axioms from_moments

end TiltMixed

end
end Landau.Sharp
