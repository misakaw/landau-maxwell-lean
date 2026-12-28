module
public import Sharp.Arc28Step
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


variable {E : Type*} [TopologicalSpace E] {e : E} {F G : E → Jet}

structure Regular (F : E → Jet) (e : E) : Prop where
  base : ContinuousAt (fun z => (F z).base) e
  drift : ContinuousAt (fun z => (F z).drift) e
  noise : ContinuousAt (fun z => (F z).noise) e

theorem Regular.mul {H : E → ℝ} (hf : Regular F e) (hg : Regular G e) (hh : ContinuousAt H e) :
    Regular (fun z => (F z).mul (H z) (G z)) e := by
  obtain ⟨ha,hb,hc⟩ := hf
  obtain ⟨hd,he',hf'⟩ := hg
  constructor
  · exact ha.mul hd
  · exact (((hb.mul hd).add (ha.mul he')).add ((hh.mul hb).mul he')).add
      (((continuousAt_const.sub hh).mul hc).mul hf')
  exact ((ha.add (hh.mul hb)).mul hf').add (hc.mul (hd.add (hh.mul he')))

theorem regular_monomial {H : E → ℝ} {Z : E → Coord → Jet}
    (hh : ContinuousAt H e) (hz : ∀ i, Regular (fun u => Z u i) e) (I : List Coord) :
    Regular (fun u => monomial (H u) (Z u) I) e := by
  induction I with
  | nil => exact ⟨continuousAt_const, continuousAt_const, continuousAt_const⟩
  | cons i I ih => exact (hz i).mul ih hh

abbrev Param := ℝ × (ℝ × State)

def compactSet : Set Param :=
  Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:State) 1)

theorem compact_parameters : IsCompact compactSet :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))

theorem jets_regular (z : ℝ × Param) (hz : z.1 ≤ 1) (i : Coord) :
    Regular (fun v : ℝ × Param => jets v.2.1 v.1 v.2.2.1 v.2.2.2 i) z := by
  have hd : 2-z.1 ≠ 0 := by linarith
  cases i <;> constructor <;>
    simp only [jets,r₁,r₂,i₁,i₂,source,dr₁,dr₂,di₁,di₂,dsource] <;>
    fun_prop (disch := exact hd)

def normalized (I : List Coord) (v : ℝ × Param) :=
  drift I v.2.1 v.1 v.2.2.1 v.2.2.2

theorem normalized_continuous (I : List Coord) :
    ContinuousOn (normalized I) (Icc 0 1 ×ˢ compactSet) := by
  intro z hz
  exact (regular_monomial (H:=Prod.fst)
    (Z:=fun v : ℝ × Param => jets v.2.1 v.1 v.2.2.1 v.2.2.2)
    continuousAt_fst (jets_regular z hz.1.2) I).drift.continuousWithinAt

#print axioms normalized_continuous

end Arc

end
end Landau.Sharp
