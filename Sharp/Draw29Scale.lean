module
public import Sharp.Increment29Actual
public import Sharp.Increment29State
public import Landau.DrivingNoise
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Draw
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open Flex (Mat)
open BeamModel (beta)
open Loom (Row Table Slots atWord applyTo)
open Recursion (Linear basis)
open scoped Matrix BigOperators
variable {k i j : Fin d} {n N : ℕ} {r l b h θ : ℝ}
    {x u z : Space d}
open Increment (State Slot pack view update field drivers number expand)
open Quadrature (Node)
open ProbabilityTheory
open scoped NNReal
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ mΩ} {B : Axis d → ℝ → Ω → ℝ} {s t : ℝ} {Y : Ω → State d}

abbrev D (d : ℕ) := Increment.size d

def squeeze (d : ℕ) := MeasurableEquiv.piCongrLeft (fun _ : Fin (D d) => ℝ) (number d)

theorem inverse (w : Axis d → ℝ) : expand (squeeze d w) = w := by
  funext a
  exact MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ => ℝ) (number d) w a

def raw (B : Axis d → ℝ → Ω → ℝ) (s t : ℝ) (w : Ω) : Space (D d) :=
  squeeze d (brownStep B s t w)

def dilate (δ : ℝ) (v : Space d) := Real.sqrt δ • v

theorem scaled (d : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (Quadrature.law d).map (dilate δ) = Measure.pi (fun _ : Fin d => gaussianReal 0 δ.toNNReal) := by
  let f := fun (_ : Fin d) (x : ℝ) => Real.sqrt δ*x
  have hf (i : Fin d) : Measurable (f i) := measurable_const.mul measurable_id
  have he (i : Fin d) : (gaussianReal 0 1).map (f i) = gaussianReal 0 δ.toNNReal := by
    rw [show f i = (Real.sqrt δ*·) from rfl,gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    exact NNReal.eq ((Real.sq_sqrt hδ).trans (Real.coe_toNNReal δ hδ).symm)
  have hm := Measure.pi_map_pi (μ:=fun _ : Fin d => gaussianReal 0 1) (f:=f)
    (fun i => (hf i).aemeasurable)
  simp only [he] at hm
  exact hm

theorem raw_joint {U : Type} {m : MeasurableSpace U} (f g : Axis d → U → ℝ)
    (hf : ∀ a, Measurable[m] (f a)) (hg : ∀ a, Measurable[m] (g a)) :
    Measurable[m] (fun w => squeeze d (fun a => f a w - g a w)) := by
  let _ := m
  exact (squeeze d).measurable.comp (Measurable.of_eval fun a => (hf a).sub (hg a))

theorem raw_adapted (hB : StandardDrivers P F B) (hst : s ≤ t) :
    Measurable[F t] (raw B s t) := by
  exact raw_joint (m:=F t) (fun a => B a t) (fun a => B a s)
    (fun a => hB.adapted a t) (fun a => (hB.adapted a s).mono (F.mono hst) le_rfl)

theorem raw_law (hB : StandardDrivers P F B) (hs : 0 ≤ s) (hst : s ≤ t) :
    P.map (raw B s t) = (Quadrature.law (D d)).map (dilate (t-s)) := by
  have hb : Measurable (brownStep B s t) :=
    Measurable.of_eval fun a => (hB.adapted a).measurable.sub (hB.adapted a).measurable
  rw [scaled _ (sub_nonneg.mpr hst)]
  change P.map (squeeze d ∘ brownStep B s t) = _
  rw [← Measure.map_map (squeeze d).measurable hb,hB.increments s t hs hst]
  exact Measure.pi_map_piCongrLeft (β:=fun _ => ℝ) (number d)
    (fun _ => gaussianReal 0 (t-s).toNNReal)

theorem independent (hB : StandardDrivers P F B) (hs : 0 ≤ s) (hst : s ≤ t)
    (hy : Measurable[F s] Y) : Y ⟂ᵢ[P] raw B s t := by
  have hi : brownStep B s t ⟂ᵢ[P] Y := (IndepFun_iff_Indep _ _ _).2
    (indep_of_indep_of_le_right (hB.past s t hs hst) hy.comap_le)
  exact hi.symm.comp measurable_id (squeeze d).measurable

#print axioms inverse
#print axioms raw_law
#print axioms independent

end Draw
end
end Landau.Sharp
