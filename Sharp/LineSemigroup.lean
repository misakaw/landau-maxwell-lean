module
public import Sharp.NoiseFamily
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000



structure LineSemigroup (P : ℝ → Measure ℝ) : Prop where
  prob : ∀ s, 0 ≤ s → IsProbabilityMeasure (P s)
  add : ∀ r s, 0 ≤ r → 0 ≤ s →
    P (r+s) = ((P r).prod (P s)).map (fun z => z.1+z.2)

variable {P Q : ℝ → Measure ℝ} {f : ℝ → ℝ} {L r s : ℝ}

theorem noise_composition (hP : LineSemigroup P) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ L) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    shiftNoise (P (r+s)) f = shiftNoise (P r) (shiftNoise (P s) f) := by
  have := hP.prob r hr
  have := hP.prob s hs
  funext z
  have hm : Measurable (fun x : ℝ => f (z-x)) := hf.comp (by fun_prop)
  have ha : Measurable (fun x : ℝ × ℝ => x.1+x.2) := by fun_prop
  have hi : Integrable (fun x : ℝ × ℝ => f (z-(x.1+x.2))) ((P r).prod (P s)) :=
    (integrable_const L).mono' (hm.comp ha).aestronglyMeasurable
      (ae_of_all _ fun x => hb _)
  unfold shiftNoise
  rw [hP.add r s hr hs,integral_map ha.aemeasurable hm.aestronglyMeasurable,integral_prod _ hi]
  simp only [sub_add_eq_sub_sub]

theorem noise_exchange (A B : Measure ℝ) [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ L) :
    shiftNoise A (shiftNoise B f) = shiftNoise B (shiftNoise A f) := by
  funext z
  have hi : Integrable (fun w : ℝ × ℝ => f (z-w.1-w.2)) (A.prod B) :=
    (integrable_const L).mono' (hf.comp (show Measurable (fun w : ℝ × ℝ => z-w.1-w.2)
      by fun_prop)).aestronglyMeasurable (ae_of_all _ fun _ => hb _)
  have h := (integral_prod _ hi).symm.trans (integral_prod_symm _ hi)
  unfold shiftNoise
  refine h.trans ?_
  exact integral_congr_ae (ae_of_all _ fun y =>
    integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [sub_right_comm]))

theorem noise_regular (A : Measure ℝ) [IsProbabilityMeasure A]
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ L) :
    Measurable (shiftNoise A f) ∧ ∀ z, ‖shiftNoise A f z‖ ≤ L := by
  have h : Measurable (fun w : ℝ × ℝ => f (w.1-w.2)) :=
    hf.comp (measurable_fst.sub measurable_snd)
  refine ⟨(h.stronglyMeasurable.integral_prod_right' (ν := A)).measurable,?_⟩
  intro z
  have he := norm_integral_le_of_norm_le_const (μ := A) (f := fun x => f (z-x))
    (ae_of_all _ fun x => hb (z-x))
  simpa [shiftNoise] using he

def lineMix (f : ℝ → ℝ) (P Q : ℝ → Measure ℝ) (r l : ℝ) :=
  shiftNoise (P r) (shiftNoise (Q l) f)

theorem line_first (hP : LineSemigroup P) (hQ : LineSemigroup Q)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ L) (hr : 0 ≤ r) (hs : r ≤ s)
    {l : ℝ} (hl : 0 ≤ l) :
    lineMix f P Q s l = shiftNoise (P (s-r)) (lineMix f P Q r l) := by
  have := hQ.prob l hl
  obtain ⟨hm,hB⟩ := noise_regular (Q l) hf hb
  simpa only [lineMix,sub_add_cancel] using noise_composition hP hm hB (sub_nonneg.mpr hs) hr

theorem line_second (hP : LineSemigroup P) (hQ : LineSemigroup Q)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ L) (hr : 0 ≤ r) (hs : r ≤ s)
    {l : ℝ} (hl : 0 ≤ l) :
    lineMix f P Q l s = shiftNoise (Q (s-r)) (lineMix f P Q l r) := by
  have := hP.prob l hl
  have := hQ.prob r hr
  have := hQ.prob (s-r) (sub_nonneg.mpr hs)
  obtain ⟨hm,hB⟩ := noise_regular (Q r) hf hb
  have hh := noise_composition hQ hf hb (sub_nonneg.mpr hs) hr
  rw [sub_add_cancel] at hh
  unfold lineMix
  rw [hh,noise_exchange (P l) (Q (s-r)) hm hB]

#print axioms line_first
#print axioms line_second

end
end Landau.Sharp
