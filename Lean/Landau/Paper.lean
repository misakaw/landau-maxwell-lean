module

public import Landau.PaperEquivalence

@[expose] public section

/-!
# The paper's estimates in the variables of the input equation

See PaperStatement.lean for every definition in the main estimate. No
field in Solution postulates a decay law, an entropy inequality, or any
positive-time regularity of the density.
-/

namespace Landau.Paper
open MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ : V d → ℝ} {m s t : ℝ}

/-- Exponential decay at every pair of times, including s = t and s = 0. -/
theorem no_wait (hd : 2 ≤ d) (h : Solution f f₀) (hm : 0 < m)
    (hmass : (∫ v, f₀ v) = m) (hs : 0 ≤ s) (hst : s ≤ t) :
    production (f t) ≤ ENNReal.ofReal (Real.exp (-2*m*(t-s))) * production (f s) := by
  rw [production_eq (h.slices _ (hs.trans hst)),production_eq (h.slices _ hs)]
  exact (((solution_iff hd).mp h).landau_maxwell hm hmass).1 s t hs hst

/-- The comparison with denominator 128*d, spelling out both branches of the rational bound. -/
theorem comparison (hd : 2 ≤ d) (h : Solution f f₀) (hm : 0 < m)
    (hmass : (∫ v, f₀ v) = m) (hs : 0 ≤ s) (hst : s < t) :
    let y := scaled m (f s)
    let factor := Real.exp (-2*m*(t-s))
    let cap := ENNReal.ofReal (128*d/(Real.exp (2*m*(t-s))-1))
    let rhs := if y = ⊤ then cap else
      ENNReal.ofReal (factor*y.toReal / (1+(1-factor)*y.toReal/(128*d)))
    scaled m (f t) ≤ rhs ∧ rhs ≤ cap := by
  have hc := (((solution_iff hd).mp h).landau_maxwell hm hmass).2.1 s t hs hst
  simpa only [scaled,production_eq (h.slices _ hs),production_eq (h.slices _ (hs.trans hst.le)),
    Velocity.perMass,Velocity.comparison,mul_assoc] using! hc

theorem positive_time (hd : 2 ≤ d) (h : Solution f f₀) (hm : 0 < m)
    (hmass : (∫ v, f₀ v) = m) (ht : 0 < t) : production (f t) ≠ ⊤ := by
  rw [production_eq (h.slices _ ht.le)]
  exact (((solution_iff hd).mp h).landau_maxwell hm hmass).2.2.1 t ht

theorem strict (hd : 2 ≤ d) (h : Solution f f₀) (hm : 0 < m)
    (hmass : (∫ v, f₀ v) = m) (hs : 0 ≤ s) (hst : s < t) (hp : 0 < production (f s)) :
    production (f t) < ENNReal.ofReal (Real.exp (-2*m*(t-s))) * production (f s) := by
  rw [production_eq (h.slices _ hs)] at hp ⊢
  rw [production_eq (h.slices _ (hs.trans hst.le))]
  exact (((solution_iff hd).mp h).landau_maxwell hm hmass).2.2.2.1 s t hs hst hp

theorem equality (hd : 2 ≤ d) (h : Solution f f₀) (hm : 0 < m)
    (hmass : (∫ v, f₀ v) = m) (hs : 0 ≤ s) (hst : s < t) :
    (production (f t) = ENNReal.ofReal (Real.exp (-2*m*(t-s))) * production (f s) ↔
      Velocity.Maxwellian (f s)) := by
  rw [production_eq (h.slices _ hs),production_eq (h.slices _ (hs.trans hst.le))]
  exact (((solution_iff hd).mp h).landau_maxwell hm hmass).2.2.2.2 s t hs hst

/-- Any proposed improvement of the factor fails even at the specified
pair of times and on smooth positive radial data of the specified mass. -/
theorem optimal_factor (hd : 2 ≤ d) (hm : 0 < m) (hs : 0 ≤ s) (hst : s < t)
    {c : ℝ} (hc : c < Real.exp (-2*m*(t-s))) :
    ∃ f : ℝ → V d → ℝ, Solution f (f 0) ∧ (∫ v, f 0 v) = m ∧
      (∀ u, 0 ≤ u → ContDiff ℝ ∞ (f u) ∧ (∀ v, 0 < f u v) ∧
        (∀ x y, radiusSq x = radiusSq y → f u x = f u y) ∧ production (f u) ≠ ⊤) ∧
      0 < production (f s) ∧ ENNReal.ofReal c * production (f s) < production (f t) := by
  obtain ⟨f,h,hr,he,hp,hv⟩ := Velocity.sharp_interval_jqhl hd hm hs hst hc
  have hf := (solution_iff hd).mpr h
  refine ⟨f,hf,he,fun u hu => ⟨hr.smooth u hu,hr.pos u hu,hr.radial u hu,?_⟩,?_⟩
  · rw [production_eq (hf.slices _ hu)]
    exact hr.finite u hu
  rw [production_eq (hf.slices _ hs),production_eq (hf.slices _ (hs.trans hst.le))]
  exact ⟨hp,hv⟩

/-- The class is nonempty for each admissible input. -/
theorem well_posed (hd : 2 ≤ d) (h₀ : Admissible f₀) (hm : 0 < ∫ v, f₀ v) :
    ∃ f, Solution f f₀ ∧ ∀ g, Solution g f₀ → ∀ t, 0 ≤ t → f t =ᵐ[volume] g t := by
  obtain ⟨f,h,_,_,hu⟩ := (admissible_iff.mp h₀).solve hd hm
  exact ⟨f,(solution_iff hd).mpr h,fun _ k => hu _ ((solution_iff hd).mp k)⟩

end
end Landau.Paper
