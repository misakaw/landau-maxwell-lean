module
public import Sharp.TriEntropy28Compact
public import Sharp.TriEntropy28Uniform
public import Sharp.HighLaw28UI
public import Sharp.ShiftActual28
public import Sharp.Pivot28Support
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

open TriMoment.Rotation
open Landau.Dynamics Landau.Velocity.Atom
variable {q δ η t : ℝ} {μ : Measure Point3}

/-- Only convergence against compactly supported continuous functions is needed. -/
def Weak (q δ η : ℝ) (X : Point3) (ρ : Measure Point3) :=
  ∀ φ : Point3 → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun N => Landau.Velocity.pairing (treeMeasure q δ η N X) φ) atTop (𝓝 (Landau.Velocity.pairing ρ φ))

def Tags (q δ η : ℝ) (μ : Measure Point3) (t : ℝ) :=
  ∀ X : Point3, Weak q δ η X (tagLaw μ X 1 t)

theorem Admissible.entropy_of_weak (h : Admissible q δ η) (v : Tag) (z : ℝ)
    {ρ : Measure Point3} [IsProbabilityMeasure ρ]
    (hw : Weak q δ η ((v.dilate z).launch (TriMoment.Estimates.width q)) ρ) :
    Tendsto (fun N => treeEntropy q δ η N v z) atTop (𝓝 (Moving.H ρ)) := by
  let X := (v.dilate z).launch (TriMoment.Estimates.width q)
  have hh := Moving.strong_H (μ:=ρ) (ρ:=fun N => treeMeasure q δ η N X)
    (F:=fun N => treeDensity q δ η N X) (C:=1+(floorCov q δ)⁻¹)
    (M:=1+q^4*r2 X+3*topCov q δ) (by decide : 2 ≤ 3) hw
    ((eventually_gt_atTop 0).mono fun N hN => ⟨rfl,h.raw_bv hN X⟩)
    ((eventually_gt_atTop 0).mono fun N hN => h.weight hN X)
  apply hh.2.2.2.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  exact Moving.H_eq (h.raw_bv hN X).toDensity rfl

theorem dilated_label (v : Tag) (s z : ℝ) :
    (v.dilate z).launch s =
      v.launch s 0 • e 0 + z • Shift.off 0 (v.launch s) := by
  funext i
  simp only [Shift.off, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  fin_cases i <;> simp [Tag.launch_eq,Tag.dilate,e,beam] <;> ring

theorem Admissible.entropy_of_tags (h : Admissible q δ η) (hw : Tags q δ η μ t)
    (hμ : Standard μ) (ht : 0 < t) (v : Tag) (z : ℝ) :
    Tendsto (fun N => treeEntropy q δ η N v z) atTop
      (𝓝 (Shift.dilation μ 0 t (v.launch (TriMoment.Estimates.width q)) z)) := by
  let X := (v.dilate z).launch (TriMoment.Estimates.width q)
  let : IsProbabilityMeasure (tagLaw μ X 1 t) :=
    (HighLaw28.tagLaw_linear (by decide) μ X hμ).prob t ht.le
  rw [Shift.dilation,← dilated_label]
  exact h.entropy_of_weak v z (hw X)

theorem Admissible.action_of_tags (h : Admissible q δ η) (hw : Tags q δ η μ t)
    (hμ : Standard μ) (ht : 0 < t) (ht' : t ≤ 1/2) (v : Tag) :
    Tendsto (fun N => treeAction q δ η N v) atTop
      (𝓝 (deriv (Shift.dilation μ 0 t (v.launch (TriMoment.Estimates.width q))) 1)) := by
  have hd := Shift.dilation_diff (by decide : 2 ≤ 3) hμ ht ht' 0
    (v.launch (TriMoment.Estimates.width q)) (show (0:ℝ) ≤ 1 by norm_num)
  exact Dual.Prompt.Pivot.sloped_limit (K:=relativeCap q δ v)
    (V:=fun N z => treeEntropy q δ η N v z) hd.hasDerivAt
    (Eventually.of_forall (h.entropy_of_tags hw hμ ht v))
    (Eventually.of_forall fun z => (eventually_gt_atTop 0).mono fun N hn => h.tree_support hn v z)

#print axioms Admissible.entropy_of_weak
#print axioms Admissible.action_of_tags

end TriEntropy
end
end Landau.Sharp
