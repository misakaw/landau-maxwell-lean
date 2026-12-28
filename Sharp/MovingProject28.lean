module
public import Sharp.MovingSystem28
public import Sharp.ClockTag
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Moving

open Landau.Velocity.Atom

variable {j i k : Fin d} {v w : Space d}


theorem axis_eq (hd : 2 ≤ d) (j : Fin d) (hh : 0 ≤ h) (v : Space d)
    (hik : i ≠ k) (x : Space d) :
    Landau.Velocity.Atom.width (frame j) h k * axialPart j h v i k x =
      Real.sqrt h * fromAtom (frame j) (start j h v) h x i := by
  by_cases hk : k = j
  · subst k
    simp only [width_eq hd,ite_true,axialPart,fromAtom,stretch,Pi.add_apply,
      start,ite_eq_right hik]
    linear_combination -(x i + v i) * Real.mul_self_sqrt hh
  simp only [width_eq hd,ite_eq_right hk,axialPart]

theorem spin_eq (hd : 2 ≤ d) (j : Fin d) (hh : 0 ≤ h) (v : Space d)
    (i k : Fin d) (x : Space d) :
    stretch (frame j) h (spin j h v i k x) =
      Real.sqrt h • spinVec i k (fromAtom (frame j) (start j h v) h x) := by
  rcases eq_or_ne i k with rfl | hik
  · simp [spin,spinVec]
  rw [spin,stretch_sub,stretch_basis,stretch_basis,axis_eq hd j hh v hik,
    axis_eq hd j hh v hik.symm,spinVec,smul_sub,smul_smul,smul_smul]

theorem noise_eq (hd : 2 ≤ d) (j : Fin d) (hh : 0 < h) (μ : Measure (Space d))
    (v : Space d) (a : Channel d) (t : ℝ) (x : Space d) :
    stretch (frame j) h (noise j h v (data j h μ) a t x) =
      Real.sqrt h • maxwellNoise (prescribed μ) a (h*t)
        (fromAtom (frame j) (start j h v) h x) := by
  rcases a with i | ⟨i,k⟩
  · rw [noise,stretch_basis,maxwellNoise,smul_smul,mul_left_comm (Landau.Velocity.Atom.width (frame j) h i),
      width_root hd j hh,mul_left_comm]
  · rw [noise,stretch_smul,spin_eq hd j hh.le,maxwellNoise,smul_comm]

theorem step_eq (hd : 2 ≤ d) (j : Fin d) (hh : 0 < h) (μ : Measure (Space d))
    (v : Space d) (δ : ℝ) (n : ℕ) (a : Walk.Event d) (x : Space d) :
    fromAtom (frame j) (start j h v) h ((system j h v (data j h μ)).step δ n a x) =
      (Walk.physical μ).step (h*δ) n a (fromAtom (frame j) (start j h v) h x) := by
  change fromAtom (frame j) (start j h v) h
      (move δ x (scaledDrift (frame j) (start j h v) h x)
        (noise j h v (data j h μ) a.1 (n*δ) x) a.2) =
    move (h*δ) (fromAtom (frame j) (start j h v) h x)
      ((-2:ℝ) • fromAtom (frame j) (start j h v) h x)
      (maxwellNoise (prescribed μ) a.1 (n*(h*δ))
        (fromAtom (frame j) (start j h v) h x)) a.2
  conv_lhs => rw [fromAtom]
  rw [move,move,Real.sqrt_mul hh.le,mul_left_comm (n:ℝ) h δ]
  split <;> simp only [stretch_sub,stretch_add,stretch_smul,stretch_drift _ _ hh.le,
    noise_eq hd j hh,smul_smul,← mul_assoc δ h (-2:ℝ),mul_comm δ h,
    mul_comm (Real.sqrt δ) (Real.sqrt h)]
  all_goals unfold fromAtom; abel

theorem project_law (hd : 2 ≤ d) (j : Fin d) (hh : 0 < h) (μ : Measure (Space d))
    (v : Space d) (n k : ℕ) :
    ((system j h v (data j h μ)).law (Measure.dirac 0) (mesh 1 n) k).map
      (fromAtom (frame j) (start j h v) h) =
        (Walk.physical μ).law (Measure.dirac (start j h v)) (mesh h n) k := by
  have hm : mesh h n = h * mesh 1 n := by simp [mesh]
  rw [Walk.System.law,project ((system j h v (data j h μ)).step_meas _)
    ((Walk.physical μ).step_meas (h*mesh 1 n))
      (fromAtom_smooth (frame j) (start j h v) h).continuous.measurable
      (step_eq hd j hh μ v _),Measure.map_dirac,fromAtom_zero,hm]
  rfl

variable [NeZero d]

theorem terminal_eq (hd : 2 ≤ d) (j : Fin d) (hh : 0 < h) (μ : Measure (Space d))
    (v : Space d) :
    (terminal (system j h v (data j h μ))).map (fromAtom (frame j) (start j h v) h) =
      tagLaw μ (start j h v) h h := by
  have hm := (fromAtom_smooth (frame j) (start j h v) h).continuous
  have := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr
    (terminal_prob (system j h v (data j h μ)))
  have hp : IsProbabilityMeasure (tagLaw μ (start j h v) h h) :=
    (Walk.physical μ).curve_prob (μ := Measure.dirac (start j h v)) h _
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hf : Continuous (fun x => f x) := f.continuous
  obtain ⟨B,hb⟩ := f.2.exists_bound_of_continuous hf
  obtain ⟨_,hu⟩ := (affine j h v (data j h μ)).controlled 1 zero_le_one
  obtain ⟨_,hv⟩ := (physical_affine μ).controlled h hh.le
  have hl := hu.end_limit (dirac_second 0) zero_lt_one (hf.comp hm) (fun x => hb _)
  have hr := hv.end_limit (dirac_second (start j h v)) hh hf hb
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
  refine tendsto_nhds_unique hl (hr.congr fun n => ?_)
  rw [← project_law hd j hh,pairing,pairing,integral_map hm.aemeasurable
    hf.aestronglyMeasurable]
  rfl

/-- Exact finite-time representation of every tagged branch in a moving
frame. All choices of axial direction and all initial labels are allowed. -/
theorem tag_eq {ι : Type*} [Fintype ι] {A : Cloud ι d}
    (hd : 2 ≤ d) (hs : Standard A.start) (j : Fin d) (hh : 0 < h) (k : ι) :
    (terminal (system j h (label j h (A.z k)) (data j h A.start))).map
      (fromAtom (frame j) (A.z k) h) = tagFlow A k h := by
  have he := terminal_eq hd j hh A.start (label j h (A.z k))
  rw [start_label j hh] at he
  exact he.trans ((Cloud.tagged_branches hs hd hh).tagged
    (Cloud.tagged_branches hs hd zero_lt_one) hs hd k hh.le)

#print axioms tag_eq

end Moving

end
end Landau.Sharp
