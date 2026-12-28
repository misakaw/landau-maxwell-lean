module
public import Sharp.ScaleCov28Mixed
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.style.haveILetI false

variable {d : ℕ} [NeZero d] {μ ρ : Measure (Space d)}

namespace Shift

def sectionResidual (E : Experiment d) (ρ : Measure (Space d))
    (t : ℝ) (i : Fin d) (w : Records d) (z : Space d) : ℝ :=
  (clockPosition E ρ t (w,z) - clockPosition E ρ t (w,0)) i -
    Real.exp (-2*t) * z i

theorem sectionResidual_mean (E : Experiment d) (hd : 2 ≤ d)
    (hr : Standard ρ) (z : Space d) (i : Fin d) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t) :
    Mean E.P
      (((Real.exp (-clockRate s t) - Real.exp (-clockAxisRate d s t)) / d) * r2 z +
        (Real.exp (-clockAxisRate d s t) - Real.exp (-2*s)*Real.exp (-2*t)) * z i^2)
      (fun w => sectionResidual E ρ s i w z * sectionResidual E ρ t i w z) := by
  let X (u : ℝ) (w : Records d) (v : Space d) := clockPosition E ρ u (w,v) i
  let U := Real.exp (-2*s) * z i
  let V := Real.exp (-2*t) * z i
  let Gp := (clockAxisGram ρ i z s t + clockGram ρ z s t) / d
  let Gm := (clockAxisGram ρ i (-z) s t + clockGram ρ (-z) s t) / d
  let G0 := (clockAxisGram ρ i 0 s t + clockGram ρ 0 s t) / d
  have hsym (u : ℝ) (w : Records d) :
      clockPosition E ρ u (w,z) i + clockPosition E ρ u (w,-z) i =
        2 * clockPosition E ρ u (w,0) i := by
    have hf := E.flow_affine (clock_affine ρ u) 1 w
    have h := hf z (-z) 1
    have hz : z + (1:ℝ) • (-z) = 0 := by module
    rw [hz, one_smul] at h
    change clockPosition E ρ u (w,0) - clockPosition E ρ u (w,z) =
      clockPosition E ρ u (w,-z) - clockPosition E ρ u (w,0) at h
    have hh : clockPosition E ρ u (w,z) + clockPosition E ρ u (w,-z) =
        2 • clockPosition E ρ u (w,0) := by
      linear_combination (-1) * h
    have hi := congrFun hh i
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hi
  have hcross (w : Records d) :
      X s w z * X t w z + X s w (-z) * X t w (-z) -
        2 * X s w 0 * X t w 0 =
      2 * (X s w z - X s w 0) * (X t w z - X t w 0) := by
    have h1 := hsym s w
    have h2 := hsym t w
    dsimp [X] at h1 h2 ⊢
    have hn1 : clockPosition E ρ s (w,-z) i - clockPosition E ρ s (w,0) i =
        -(clockPosition E ρ s (w,z) i - clockPosition E ρ s (w,0) i) := by linarith
    have hn2 : clockPosition E ρ t (w,-z) i - clockPosition E ρ t (w,0) i =
        -(clockPosition E ρ t (w,z) i - clockPosition E ρ t (w,0) i) := by linarith
    calc
      _ = (clockPosition E ρ s (w,z) i - clockPosition E ρ s (w,0) i) *
            (clockPosition E ρ t (w,z) i - clockPosition E ρ t (w,0) i) +
          (clockPosition E ρ s (w,-z) i - clockPosition E ρ s (w,0) i) *
            (clockPosition E ρ t (w,-z) i - clockPosition E ρ t (w,0) i) := by
        linear_combination h1 * clockPosition E ρ t (w,0) i +
          h2 * clockPosition E ρ s (w,0) i
      _ = _ := by
        rw [hn1, hn2]
        ring
  have hp : Mean E.P Gp (fun w => X s w z * X t w z) := by
    simpa [X, Gp] using Blur.section_cross E hd hr z hs ht i
  have hm : Mean E.P Gm (fun w => X s w (-z) * X t w (-z)) := by
    simpa [X, Gm] using Blur.section_cross E hd hr (-z) hs ht i
  have h0 : Mean E.P G0 (fun w => X s w 0 * X t w 0) := by
    simpa [X, G0] using Blur.section_cross E hd hr 0 hs ht i
  have hresp : Mean E.P ((Gp + Gm - 2*G0)/2)
      (fun w => (X s w z-X s w 0)*(X t w z-X t w 0)) := by
    have h := (hp.add hm).sub (h0.scale 2)
    have h' := h.div 2
    refine (Mean.change_value h' ?_).congr ?_
    · ring
    · intro w
      dsimp [X]
      nlinarith [hcross w]
  have hmeanS : Mean E.P U (fun w => X s w z-X s w 0) := by
    have h := (Blur.point_mean E hd hr z hs i).sub (Blur.point_mean E hd hr 0 hs i)
    simpa [X, U] using h
  have hmeanT : Mean E.P V (fun w => X t w z-X t w 0) := by
    have h := (Blur.point_mean E hd hr z ht i).sub (Blur.point_mean E hd hr 0 ht i)
    simpa [X, V] using h
  have hprod := (hresp.sub (hmeanS.scale V)).sub (hmeanT.scale U)
    |>.add (Mean.const (μ := E.P) (U*V))
  have hformula : (Gp + Gm - 2*G0)/2 - V*U - U*V + U*V =
      ((Real.exp (-clockRate s t) - Real.exp (-clockAxisRate d s t))/d) * r2 z +
        (Real.exp (-clockAxisRate d s t)-Real.exp (-2*s)*Real.exp (-2*t))*z i^2 := by
    simp [Gp, Gm, G0, U, V, clockAxisGram, clockGram, clockResponse,
      clockAxis, clockDot, r2]
    field_simp
    ring
  refine (Mean.change_value hprod hformula).congr ?_
  intro w
  simp only [sectionResidual]
  dsimp [X, U, V]
  ring

theorem sideCentered_mixed_formula (E : Experiment d) (hd : 2 ≤ d)
    (hr : Standard ρ) (hs : Standard μ) (j i : Fin d)
    (s t : ℝ) (hs' : 0 < s) (ht : 0 < t) :
    Mean (E.P.prod μ)
      (((Real.exp (-clockRate s t) - Real.exp (-clockAxisRate d s t)) / d) *
          (d - diagonal μ j) +
        (Real.exp (-clockAxisRate d s t) - Real.exp (-2*s)*Real.exp (-2*t)) *
          (if i = j then 0 else diagonal μ i))
      (fun p => sideCentered E ρ j s p i * sideCentered E ρ j t p i) := by
  haveI : IsProbabilityMeasure μ := hs.prob
  have hi : Integrable (fun p : World d =>
      sideCentered E ρ j s p i * sideCentered E ρ j t p i) (E.P.prod μ) :=
    (sideCentered_mem_general E hd hr hs j i s hs').integrable_mul
      (sideCentered_mem_general E hd hr hs j i t ht)
  let A := (Real.exp (-clockRate s t) - Real.exp (-clockAxisRate d s t)) / d
  let B := Real.exp (-clockAxisRate d s t) - Real.exp (-2*s)*Real.exp (-2*t)
  have hside : Mean μ (d - diagonal μ j) (fun z : Space d => r2 (off j z)) := by
    have h := (hs.total).sub (hs.mean_second j)
    refine (h.change_value rfl).congr ?_
    intro z
    exact (off_sq j z).symm
  have hcoord : Mean μ (if i = j then 0 else diagonal μ i)
      (fun z : Space d => (off j z i)^2) := by
    by_cases hij : i = j
    · subst i
      have hz : (fun z : Space d => (off j z j)^2) = fun _ => (0:ℝ) := by
        funext z
        simp [off, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e]
      simpa [hz] using (Mean.const (μ := μ) (0:ℝ))
    · have hz : (fun z : Space d => (off j z i)^2) = fun z => z i^2 := by
        funext z
        have hji : j ≠ i := Ne.symm hij
        simp [off, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e, hji]
      simpa [hij, hz] using hs.mean_second i
  have hlabels : Mean μ (A * (d - diagonal μ j) + B *
      (if i = j then 0 else diagonal μ i))
      (fun z : Space d => A * r2 (off j z) + B * (off j z i)^2) := by
    exact (hside.scale A).add (hcoord.scale B)
  have hfun : (fun p : World d => sideCentered E ρ j s p i *
      sideCentered E ρ j t p i) = fun p => sectionResidual E ρ s i p.1 (off j p.2) *
        sectionResidual E ρ t i p.1 (off j p.2) := by
    funext p
    simp [sectionResidual, sideCentered, sideResponse, off, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, e]
  have hres : Integrable (fun p : World d => sectionResidual E ρ s i p.1 (off j p.2) *
      sectionResidual E ρ t i p.1 (off j p.2)) (E.P.prod μ) :=
    hi.congr (ae_of_all _ fun p => congrFun hfun p)
  rw [hfun]
  refine ⟨?_, ?_⟩
  · exact hres
  rw [integral_prod_symm _ hres]
  calc
    (∫ z, ∫ w, sectionResidual E ρ s i w (off j z) *
        sectionResidual E ρ t i w (off j z) ∂E.P ∂μ)
      = ∫ z, A * r2 (off j z) + B * (off j z i)^2 ∂μ := by
          apply integral_congr_ae
          filter_upwards with z
          simpa [A, B] using (sectionResidual_mean E hd hr (off j z) i s t hs' ht).value
    _ = A * (d - diagonal μ j) + B * (if i = j then 0 else diagonal μ i) :=
      hlabels.value

end Shift

end
end Landau.Sharp
