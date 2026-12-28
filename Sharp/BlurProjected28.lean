module
public import Sharp.BlurWork28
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


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F V : Ω → ℝ} {U : Ω × Space d → ℝ}
  {T I C R : ℝ}

/-- Project the velocity of the unobserved signal before estimating it.
The independent heat velocity contributes with a sign fixed by the
observed Fisher information. -/
theorem projected (hb : 0 < b) (i : Fin d) (h B : ℝ) (hT : 0 < T)
    (hu : MemLp U 2 (P.prod (normalNoise d b))) (hf : MemLp F 2 P) (hv : MemLp V 2 P)
    (he : Mean (P.prod (normalNoise d b)) I (fun p => (U p)^2))
    (hy : Mean (P.prod (normalNoise d b)) 1 (fun p => U p * (F p.1 + p.2 i)))
    (hn : Mean (P.prod (normalNoise d b)) (b*I) (fun p => U p * p.2 i))
    (ht : Mean P (T-b) (fun p => (F p)^2))
    (hc : Mean P C (fun p => F p * V p))
    (hr : Mean P R (fun p => (V p-B*F p)^2)) :
    (∫ p, U p * (V p.1+h*p.2 i) ∂P.prod (normalNoise d b)) ≤
      (C+b*h)/T + (h-B)*b*(I-1/T) + Real.sqrt (I-1/T) * Real.sqrt R := by
  let Q := P.prod (normalNoise d b)
  let Y : Ω × Space d → ℝ := fun p => F p.1+p.2 i
  let Z : Ω × Space d → ℝ := fun p => V p.1+B*p.2 i
  have hY : MemLp Y 2 Q := by simpa only [one_mul,Y] using lift_mem hb i hf 1
  have hZ : MemLp Z 2 Q := lift_mem hb i hv B
  have hyy : Mean Q T (fun p => (Y p)^2) := by
    simpa only [one_mul,one_pow,sub_add_cancel,Y] using lift_square hb i hf ht 1
  have hyz : Mean Q (C+B*b) (fun p => Y p*Z p) := by
    simpa only [one_mul,Y,Z] using lift_pair hb i hf hv hc 1 B
  have hres : Mean Q R (fun p => (Z p-B*Y p)^2) := by
    have := normalNoise_prob d hb
    refine (hr.preserving (measurePreserving_fst (ν := normalNoise d b))).congr ?_
    intro p
    dsimp [Z,Y]
    ring
  have hwork : Mean Q (∫ p, U p*Z p ∂Q) (fun p => U p*Z p) :=
    ⟨hu.integrable_mul hZ,rfl⟩
  have hp := projected_work hT hu hY hZ hy.value hyy.value he.value.le B
  rw [hyz.value,hres.value] at hp
  have hw : Mean Q ((∫ p, U p*Z p ∂Q) + (h-B)*(b*I))
      (fun p => U p*(V p.1+h*p.2 i)) := by
    refine (hwork.add (hn.scale (h-B))).congr ?_
    intro p
    unfold Z
    ring
  rw [hw.value]
  exact (add_le_add_left hp ((h-B)*(b*I))).trans_eq (by ring)

#print axioms projected

end Blur

end
end Landau.Sharp
