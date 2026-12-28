module
public import Sharp.Drift28Cap
public import Sharp.Beam28Base
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Early
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T : ℝ}

def heat (δ : ℝ) : Gauge := ⟨fun s => δ*s,fun _ => δ,1/2⟩

theorem valid (δ T : ℝ) (μ₀ : Measure (Space 3)) (k : Fin 3) (p : Space 3) :
    (heat δ).Valid (Clock.basic.scheme μ₀ k p T) T := by
  refine ⟨mul_zero _,fun s _ => ?_,(Clock.valid_basic T).positive⟩
  simp only [heat]
  simpa only [mul_one] using (hasDerivAt_id' s).const_mul δ

theorem pair (k : Fin 3) : ∃ i j, i ≠ k ∧ j ≠ k ∧ i ≠ j := by
  fin_cases k
  · exact ⟨1,2,by decide⟩
  · exact ⟨0,2,by decide⟩
  · exact ⟨0,1,by decide⟩

theorem triple (hi : i ≠ k) (hj : j ≠ k) (he : i ≠ j) (f : Fin 3 → ℝ) :
    ∑ m, f m = f k + f i + f j := by
  have hu : ({k,i,j} : Finset (Fin 3)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [hi.symm,hj.symm,he]
  rw [← hu]
  simp [hi.symm,hj.symm,he,add_assoc]

def hot (T s : ℝ) := 12/5*s^4 + 1/10*T^3*s
def cold (T s : ℝ) := 47/10*s^3 + 1/25*T^2*s
def dHot (T s : ℝ) := 48/5*s^3 + 1/10*T^3
def dCold (T s : ℝ) := 141/10*s^2 + 1/25*T^2

def poly (k : Fin 3) (T s : ℝ) := axis k (hot T s) (cold T s)
def speed (k : Fin 3) (T s : ℝ) := axis k (dHot T s) (dCold T s)

theorem diff (k : Fin 3) (T s : ℝ) (i : Fin 3) :
    HasDerivAt (fun t => poly k T t i) (speed k T s i) s := by
  by_cases h : i = k
  · simp only [poly,speed,axis,h,ite_true,hot,dHot]
    convert (((hasDerivAt_id' s).pow 4).const_mul (12/5 : ℝ)).add
      ((hasDerivAt_id' s).const_mul (1/10*T^3)) using 1
    norm_num
    ring
  simp only [poly,speed,axis,h, ↓reduceIte,cold,dCold]
  convert (((hasDerivAt_id' s).pow 3).const_mul (47/10 : ℝ)).add
    ((hasDerivAt_id' s).const_mul (1/25*T^2)) using 1
  norm_num
  ring

theorem poly_zero (k : Fin 3) (T : ℝ) (i : Fin 3) : 0 ≤ poly k T 0 i := by
  simp [poly,axis,hot,cold]

theorem limit_hot (T : ℝ) : hot T T = 5/2*T^4 := by unfold hot;ring
theorem limit_cold (T : ℝ) : cold T T = 237/50*T^3 := by unfold cold;ring

#print axioms triple
#print axioms diff

end Early

end Dual

end
end Landau.Sharp
