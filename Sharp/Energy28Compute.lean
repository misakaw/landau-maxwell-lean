module
public import Sharp.Energy28Shift
public import Sharp.Energy28Log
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

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

def adjusted (u : Scalar d) (q b m : Space d) : Scalar d :=
  fun x => offset q (fun i => b i * m i) x - u x

def rowValue (p r M H a b I T B : ℝ) :=
  (1/p) * (I + 2*a + a^2*T + (2*a*b+b^2)*B) - 2*r*(a*M + H*T - 2*b*B)

variable {u : Scalar d} {m₀ : Space d}

theorem Tails.adjusted_lp (h : Tails (law u)) (hu : TagFields u)
    (q b m : Space d) (c : Channel d) : MemLp (X c (adjusted u q b m)) 2 (law u) :=
  field_sub (offset_poly _ _).smooth hu.smooth (fun c => h.lp ((offset_poly _ _).channel c))
    hu.field c

variable [IsProbabilityMeasure (law u)]

theorem adjusted_second (hu : TagFields u) (q b : Space d) (i : Fin d)
    (hm : firstMoment (law u) i = m₀ i) :
    (∫ x, (D i (adjusted u q b m₀) x)^2 ∂law u) =
      info u i + 2*q i + (q i)^2*Velocity.diagonal (law u) i +
      (2*q i*b i+(b i)^2)*(m₀ i)^2 := by
  have ha : Mean (law u) (info u i) (fun x => (D i u x)^2) :=
    mean_energy (hu.field (.inl i))
  have hb : Mean (law u) 1 (fun x => x i * (-D i u x)) :=
    hu.coordinate (MeasurePreserving.id _) i
  have hc : Mean (law u) 0 (fun x => -D i u x) :=
    hu.zero (MeasurePreserving.id _) i
  have hy := hu.second.mean_coord i
  rw [hm] at hy
  have he := (((((ha.add (hb.scale (2*q i))).add
    ((hu.second.mean_second i).scale ((q i)^2))).add
    (hy.scale (2*q i*b i*m₀ i))).add
    (hc.scale (2*b i*m₀ i))).add (Mean.const ((b i*m₀ i)^2)))
  refine ((he.change_value ?_).congr ?_).value
  · ring
  intro x
  unfold adjusted
  rw [D_sub _ _ (offset_poly _ _).smooth hu.smooth,offset_D]
  ring

theorem offset_mean (hd : 2 ≤ d) (hu : TagFields u) (M q b : Space d)
    (hm : ∀ i, firstMoment (law u) i = m₀ i) :
    Mean (law u) (∑ i, (q i*M i + ((1/order d)*others q i-2*q i)*Velocity.diagonal (law u) i
      - 2*b i*(m₀ i)^2)) (Velocity.backward M (offset q (fun i => b i*m₀ i))) := by
  have he : Velocity.backward M (offset q (fun i => b i*m₀ i)) =
      fun x => ∑ i, (q i * M i + ((1/order d)*others q i - 2*q i) * (x i)^2 -
        2*(b i*m₀ i)*x i) := funext (offset_L hd M q _)
  rw [he]
  apply Mean.univ
  intro i
  refine ((Mean.const (q i*M i)).add
    ((hu.second.mean_second i).scale ((1/order d)*others q i-2*q i))).sub ?_
  exact ((hu.second.mean_coord i).scale (2*(b i*m₀ i))).change_value (by rw [hm];ring)

theorem Tails.terminal_adjusted (h : Tails (law u)) (hd : 2 ≤ d) (hu : TagFields u)
    (M p q b : Space d) (r : ℝ) (hm : ∀ i, firstMoment (law u) i = m₀ i) :
    terminal M p r u (adjusted u q b m₀) =
      (∑ i, rowValue (p i) r (M i) ((1/order d)*others q i-2*q i) (q i) (b i)
        (info u i) (Velocity.diagonal (law u) i) ((m₀ i)^2)) - 2*r*gain M u := by
  have hh : byParts M u (adjusted u q b m₀) =
      (∑ i, (q i*M i + ((1/order d)*others q i-2*q i)*Velocity.diagonal (law u) i
        - 2*b i*(m₀ i)^2)) + gain M u := by
    unfold adjusted
    rw [byParts_minus hu M (offset_poly _ _).smooth
      (fun c => h.lp ((offset_poly _ _).channel c)),
      ← (h.byParts_poly hu M (offset_poly _ _)).value,(offset_mean hd hu M q b hm).value]
  unfold terminal rowValue
  rw [hh,mul_add (2*r),sub_add_eq_sub_sub,Finset.mul_sum,← Finset.sum_sub_distrib]
  simp only [fun i => adjusted_second hu q b i (hm i)]

#print axioms adjusted_second
#print axioms Tails.terminal_adjusted

end Dual

end
end Landau.Sharp
