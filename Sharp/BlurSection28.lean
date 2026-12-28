module
public import Sharp.BlurTrace28
public import Sharp.ScaleCov28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur

open Landau.Dynamics Landau.Velocity.Atom

variable {x y z : Space d} {α β q δ : ℝ}

variable [NeZero d] {E : Experiment d} {ρ : Measure (Space d)}


variable {f : Space d → Space d → Space d → ℝ} {G : Space d → ℝ}

/-- The missing mass in the section-wise Fatou inequality is zero:
the exact second moment follows from the linear moment equation at
the given point, independently of the support of the initial law. -/
theorem section_upper (E : Experiment d) (hd : 2 ≤ d) (hs : Standard μ)
    (z : Space d) (ha : 0 < a) (hb : 0 < b)
    (hc : Continuous (fun p : Space d × Space d => f z p.1 p.2))
    (hp : ∀ x y, 0 ≤ r2 x+r2 y+r2 z+f z x y)
    (hl : Tendsto (fun n => clockObs μ z a b (f z) n (n+1)) refineNat (𝓝 (G z)))
    (hi : Integrable (fun w => clockTest E μ a b f (w,z)) E.P) :
    (∫ w, clockTest E μ a b f (w,z) ∂E.P) ≤ G z := by
  have h₁ := clock_pass_section E hd ha hb z hc hp hl
  have h₂ := (((point_gram E hd hs z ha).add (point_gram E hd hs z hb)).add
    (Mean.const (μ := E.P) (r2 z))).add (show Mean E.P
      (∫ w, clockTest E μ a b f (w,z) ∂E.P)
      (fun w => clockTest E μ a b f (w,z)) from ⟨hi,rfl⟩)
  rw [h₂.value] at h₁
  exact le_of_add_le_add_left h₁

theorem section_cross (E : Experiment d) (hd : 2 ≤ d) (hs : Standard μ)
    (z : Space d) (ha : 0 < a) (hb : 0 < b) (i : Fin d) :
    Mean E.P ((clockAxisGram μ i z a b + clockGram μ z a b)/d)
      (fun w => clockPosition E μ a (w,z) i * clockPosition E μ b (w,z) i) := by
  let G (z : Space d) := (clockAxisGram μ i z a b + clockGram μ z a b)/d
  have hi := (Shift.clock_section_mem E hd hs z a ha i).integrable_mul
    (Shift.clock_section_mem E hd hs z b hb i)
  have hc := clock_coordinate_limit hd μ i z ha hb
  have hp (x y : Space d) := (clock_pair_dom x y i).trans
    (le_add_of_nonneg_right (r2_nonneg z))
  refine ⟨hi,le_antisymm ?_ ?_⟩
  · exact section_upper (G := G) (f := fun _ x y => x i*y i)
      E hd hs z ha hb (by fun_prop)
      (fun x y => by linarith only [(abs_le.mp (hp x y)).1]) hc hi
  have h := section_upper (G := fun z => -G z) (f := fun _ x y => -(x i*y i))
    E hd hs z ha hb (by fun_prop)
    (fun x y => by linarith only [(abs_le.mp (hp x y)).2])
    (by simpa only [clockObs,integral_neg] using hc.neg) hi.neg
  unfold clockTest at h
  rw [integral_neg] at h
  exact neg_le_neg_iff.mp h

#print axioms section_cross

end Blur

end
end Landau.Sharp
