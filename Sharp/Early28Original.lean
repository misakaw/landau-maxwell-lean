module
public import Sharp.Early28Window
public import Sharp.SharpStatement28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Early
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T : ℝ}

open Landau.Velocity.Walk Landau.Paper.TwoBeamAudit

def Region (f : ℝ → Space 3 → ℝ) (t a b : ℝ) : Prop :=
  t ≤ a ∨ ∃ w : Space 3, r2 w = 1 ∧ Thin.transverse (densityMeasure (f 0)) w ≤ order 3*b

theorem Window.original (ha : Window a b) {f : ℝ → Space 3 → ℝ}
    (hf : testData f) (ht : 0 < t) (hr : Region f t a b) :
    ENNReal.ofReal (Real.exp (2*t)-1)*Paper.production (f t) ≤ 4 := by
  have hs := (same_class h3).mp hf
  have hg := hs.datum
  let g := JQHL.positivePart f
  have hu : Normalized (densityPath g 0) := by
    refine ⟨hg.weakEq.second _ le_rfl,⟨?_⟩,hg.centered,hg.trace⟩
    exact (ENNReal.toReal_eq_one_iff _).mp hg.unit
  have h0 : densityPath g 0 = densityMeasure (f 0) := by
    have h₀ : g 0 = f 0 := funext fun x => max_eq_left (hs.pos x).le
    change densityMeasure (g 0) = _
    rw [h₀]
  have hae : canonicalDensity (densityPath g t) =ᵐ[volume] f t :=
    ((hg.slices t ht.le).canonical_ae rfl).trans (hs.slices t ht.le).ae
  have hb : ScaledD (densityPath g) t ≤ 4 := by
    rcases hr with he|⟨w,hw,he⟩
    · exact ha.early _ hg.weakEq hu _ ⟨ht,he⟩
    exact ha.near _ hg.weakEq hu w hw (h0 ▸ he) t ht
  have hx : ScaledD (densityPath g) t = Thin.actual f t := by
    rw [Thin.actual,Paper.production_eq (hf.1.slices t ht.le),← closedD_congr hae]
    rfl
  rw [hx] at hb
  rw [← Thin.actual_eq h3 hf ht]
  simpa using ENNReal.ofReal_le_ofReal hb

theorem smooth_approach (ha : 0 < a) (hb : 0 < b) (hl : r < 4) :
    ∃ (f : ℝ → Space 3 → ℝ) (w : Space 3) (t : ℝ),
      testData f ∧ r2 w = 1 ∧
        Thin.transverse (densityMeasure (f 0)) w < order 3*b ∧
        t ∈ Ioo 0 a ∧ r < Thin.actual f t := by
  obtain ⟨ε,hε,he⟩ := Thin.strict_gap h3 1 zero_lt_one
  let η := min (4-r) ε
  have hη : 0 < η := lt_min (sub_pos.mpr hl) hε
  have hu := smooth_near_sharp h3 hη
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), t < min a b :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min ha hb))
  obtain ⟨t,ht,ht',hc,f,hf,hv⟩ := (hp.and (hh.and (he.and hu))).exists
  obtain ⟨ξ,k,w,hξ,hk,hw,hg,hx⟩ := Thin.realize h3 hf
  have hD : diffusivity (ξ 0) k < t := by
    by_contra! h
    have hz := hc ξ hξ (fun i => by rw [one_mul];exact h.trans (hk.2.2 i))
    rw [hx _ ht,Thin.actual] at hz
    linarith only [hz,hv,show η ≤ ε from min_le_right _ _]
  refine ⟨f,w,t,hf,hw,?_,⟨ht,(lt_min_iff.mp ht').1⟩,?_⟩
  · rw [hg]
    exact mul_lt_mul_of_pos_left (hD.trans (lt_min_iff.mp ht').2) (order_pos h3)
  unfold Thin.actual
  norm_num at hv
  linarith only [hv,show η ≤ 4-r from min_le_left _ _]

#print axioms Window.original
#print axioms smooth_approach

end Early

end Dual

end
end Landau.Sharp
