module

public import Landau.OperatorEquation
public import Landau.AtomFamily

@[expose] public section

/-! Identification of the two Itô coefficient fields, including
the Cartesian factor √(2M) and the angular factor √(2/q). -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable {μ : Measure (Space d)} {z : Space d} {h : ℝ}

def fields (M : ℝ → Fin d → ℝ) (R : Fin d → Fin d → Space d → Space d) :
    Diffusion d
  | .inl i, t, _ => Real.sqrt (2 * M t i) • e i
  | .inr p, _, x => Real.sqrt (2 / order d) • R p.1.1 p.1.2 x

theorem represents_fields (S : System d) (M : ℝ → Fin d → ℝ)
    (R : Fin d → Fin d → Space d → Space d)
    (ha : ∀ i j x, R j i x = -R i j x) (hd : ∀ i x, R i i x = 0)
    (hc : ∀ i t x, S.noise (.inl i) t x =
      (Real.sqrt (2*count d)*Real.sqrt (M t i)) • e i)
    (hr : ∀ i j t x, S.noise (.inr (i,j)) t x =
      Real.sqrt (count d / order d) • R i j x) :
    Represents S (fields M R) := by
  have hp := count_nonneg d
  have he : Real.sqrt (count d / order d) =
      Real.sqrt (count d / 2) * Real.sqrt (2 / order d) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ count d/2)]
    congr 1
    ring
  constructor
  · intro i t x
    rw [hc,fields,smul_smul,mul_comm 2 (count d),Real.sqrt_mul hp,Real.sqrt_mul
      (by norm_num : (0:ℝ) ≤ 2),mul_assoc]
  · rintro ⟨⟨i,j⟩,_⟩ t x
    rw [hr,fields,smul_smul,he]
  · rintro ⟨⟨i,j⟩,_⟩ t x
    rw [Prod.swap_prod_mk,hr,ha i j,fields,smul_smul,he,smul_neg]
  · intro i t x
    rw [hr,hd,smul_zero]

def physical (μ : Measure (Space d)) := maxwellSystem (prescribed μ) (prescribed_cont μ)
def physicalK (μ : Measure (Space d)) := fields (prescribed μ) spinVec

theorem physical_affine (μ : Measure (Space d)) : (physical μ).Affine := by
  constructor
  · intro x y c
    change (-2:ℝ) • (x+c • y) - (-2:ℝ) • x = c • ((-2:ℝ) • y - (-2:ℝ) • (0:Space d))
    module
  · rintro (i|⟨i,j⟩) t x y c
    · simp [physical,maxwellSystem,maxwellNoise]
    · ext k
      simp only [physical,maxwellSystem,maxwellNoise,spinVec,Pi.smul_apply,Pi.add_apply,
        Pi.sub_apply,Pi.zero_apply,smul_eq_mul]
      ring

theorem physical_rep (μ : Measure (Space d)) : Represents (physical μ) (physicalK μ) :=
  represents_fields _ _ _ (fun i j x => by simp [spinVec]) (fun i x => by simp [spinVec])
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)

theorem Parametric.affine {S : ℝ → System d} (hS : Parametric S) (u : ℝ) : (S u).Affine :=
  ⟨hS.drift.affine u 0,fun a t => (hS.noise a).affine u t⟩

def physicalModel (μ : Measure (Space d)) (z : Space d) : Model d :=
  ⟨physical μ,(physical_affine μ).controlled,z⟩

theorem Experiment.physical_sde [NeZero d] {E : Experiment d} (hc : E.ContinuousPaths)
    (μ : Measure (Space d)) (z : Space d) :
    IntegralEquation E.P (fun x => (-2:ℝ) • x) (physicalK μ) E.brown
      (E.path (physicalModel μ z)) (fun _ => z) :=
  E.solves hc (physicalModel μ z) (physical_affine μ) (physical_rep μ)

end
end Landau.Velocity.Walk

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}


def localK (μ : Measure (Space d)) (z : Space d) (h : ℝ) :=
  fields (scaledM μ h) (scaledSpin μ z h)

theorem local_rep (μ : Measure (Space d)) (z : Space d) (h : ℝ) :
    Represents (localSystem μ z h) (localK μ z h) :=
  represents_fields _ _ _ (fun i j x => by simp [scaledSpin]) (fun i x => by simp [scaledSpin])
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)

def localModel (μ : Measure (Space d)) (z : Space d) (h : ℝ) : Model d :=
  ⟨localSystem μ z h,((parametric μ z).affine h).controlled,0⟩

variable [NeZero d]

theorem local_sde {E : Experiment d} (hc : E.ContinuousPaths)
    (μ : Measure (Space d)) (z : Space d) (h : ℝ) :
    IntegralEquation E.P (scaledDrift μ z h) (localK μ z h) E.brown
      (E.path (localModel μ z h)) (fun _ => 0) :=
  E.solves hc (localModel μ z h) ((parametric μ z).affine h) (local_rep μ z h)

theorem local_law (E : Experiment d) (μ : Measure (Space d)) (z : Space d) (h : ℝ) :
    E.P.map (E.path (localModel μ z h) 1) = localLaw μ z h :=
  E.path_law (localModel μ z h) zero_le_one

end
end Landau.Velocity.Atom
