module

public import Landau.CoupledModels
public import Landau.AtomGeometry

@[expose] public section

/-! The two limiting equations at h = 0.  For an exceptional direction k
the orientation of W^{kj} changes sign for j < k, since the independent
drivers are indexed by increasing pairs.  Taking k = 0 removes this case. -/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

variable {ι : Type*} [Fintype ι]


def lineDrift (k : Fin d) (c : ℝ) (_ : Space d) := (-2*c) • e k

def lineK (k : Fin d) (c : ℝ) : Diffusion d
  | .inl i, t, _ =>
    if i = k then Real.sqrt (2 * relaxationRate d * t) • e k
    else Real.sqrt (2 * (d:ℝ) / order d) • e i
  | .inr p, _, x =>
    let i := p.1.1
    let j := p.1.2
    if i = k then Real.sqrt (2 / order d) • (c • e j - x j • e k)
    else if j = k then Real.sqrt (2 / order d) • (x i • e k - c • e i)
    else 0

def frozenK (μ : Measure (Space d)) (z : Space d) : Diffusion d :=
  fun a _ _ => physicalK μ a 0 z

@[simp] theorem fromAtom_at_zero (μ : Measure (Space d)) (z x : Space d) :
    fromAtom μ z 0 x = z := by
  ext i
  simp [fromAtom,stretch]

theorem line_drift {k : Fin d} (hk : diffusivity μ k = 0) (hz : Compatible μ z) :
    scaledDrift μ z 0 = lineDrift k (z k) := by
  ext x i
  by_cases hi : i = k
  · subst i
    simp [scaledDrift,driftScale,hk,lineDrift,e]
  simp [scaledDrift,lineDrift,e,Ne.symm hi,(hz _ _ hi hk).1]

theorem line_noise (hs : Standard μ) (hd : 2 ≤ d) {k : Fin d} (hk : diffusivity μ k = 0)
    (hz : Compatible μ z) :
    localK μ z 0 = lineK k (z k) := by
  funext a t x
  rcases a with i|⟨⟨i,j⟩,hij⟩
  · by_cases hi : i = k
    · subst i
      simp only [localK,fields,lineK,scaledM_zero,hk,ite_true]
      rw [show (2:ℝ)*(t*relaxationRate d) = 2*relaxationRate d*t by ring]
    have h := axis_variance hs hd hi hk
    simp only [localK,fields,lineK,scaledM_zero,ite_eq_right hi,ite_eq_right h.2]
    rw [diffusivity,h.1,sub_zero,mul_div_assoc]
  · change i < j at hij
    by_cases hi : i = k
    · subst i
      simp [localK,fields,lineK,scaledSpin,axial,hk,(hz _ _ hij.ne' hk).2]
    by_cases hj : j = k
    · subst j
      simp [localK,fields,lineK,scaledSpin,axial,hk,hi,(hz _ _ hi hk).2]
    have h₁ := hz _ _ hi hk
    have h₂ := hz _ _ hj hk
    simp [localK,fields,lineK,scaledSpin,axial,hi,hj,h₁.1,h₁.2,h₂.1,h₂.2]

theorem frozen_drift (hp : ∀ i, diffusivity μ i ≠ 0) (z : Space d) :
    scaledDrift μ z 0 = fun _ => 0 := by
  ext x i
  simp [scaledDrift,driftScale,hp]

theorem frozen_noise (hp : ∀ i, diffusivity μ i ≠ 0) (z : Space d) :
    localK μ z 0 = frozenK μ z := by
  funext a t x
  cases a <;> simp [localK,frozenK,physicalK,fields,scaledM_zero,hp,scaledSpin,axial,spinVec]

variable [NeZero d] {E : Experiment d} {A : Cloud ι d}

/-- Equation (27) in a principal frame. -/
theorem Cloud.line_sde (hc : E.ContinuousPaths) (hs : Standard A.start) (hd : 2 ≤ d)
    (hl : Collinear ℝ (Set.range A.z)) :
    ∃ k : Fin d, diffusivity A.start k = 0 ∧ ∀ i,
      IntegralEquation E.P (lineDrift k (A.z i k)) (lineK k (A.z i k)) E.brown
        (E.path (localModel A.start (A.z i) 0)) (fun _ => 0) := by
  obtain ⟨k,hk⟩ := (Cloud.singular_iff hs hd).mpr hl
  refine ⟨k,hk,fun i => ?_⟩
  have hz := Cloud.compatible hs hd i
  rw [← line_drift hk hz,← line_noise hs hd hk hz]
  exact local_sde hc _ _ _

theorem Cloud.frozen_sde (hc : E.ContinuousPaths) (hs : Standard A.start) (hd : 2 ≤ d)
    (hl : ¬ Collinear ℝ (Set.range A.z)) (i : ι) :
    IntegralEquation E.P (fun _ => 0) (frozenK A.start (A.z i)) E.brown
      (E.path (localModel A.start (A.z i) 0)) (fun _ => 0) := by
  have hp : ∀ j, diffusivity A.start j ≠ 0 :=
    fun j hj => hl ((Cloud.singular_iff hs hd).mp ⟨j,hj⟩)
  rw [← frozen_drift hp (A.z i),← frozen_noise hp (A.z i)]
  exact local_sde hc _ _ _

end
end Landau.Velocity.Atom
