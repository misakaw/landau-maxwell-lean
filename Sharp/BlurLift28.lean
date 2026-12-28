module
public import Sharp.BlurSignal28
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
    {f g : Ω → ℝ}

theorem lift_pair {c : ℝ} (hb : 0 < b) (i : Fin d)
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hp : Mean P c (fun w => f w*g w))
    (u v : ℝ) :
    Mean (P.prod (normalNoise d b)) (c+u*v*b) (fun p =>
      (f p.1 + u*p.2 i)*(g p.1 + v*p.2 i)) := by
  have := normalNoise_prob d hb
  have hf' : Mean P (∫ w, f w ∂P) f := ⟨hf.integrable (by norm_num),rfl⟩
  have hg' : Mean P (∫ w, g w ∂P) g := ⟨hg.integrable (by norm_num),rfl⟩
  have ha := hp.preserving (measurePreserving_fst (ν := normalNoise d b))
  have hb' := (normal_square hb i).preserving (measurePreserving_snd (μ := P))
  have hx := ((ha.add ((hf'.product (normal_first hb i)).scale v)).add
    ((hg'.product (normal_first hb i)).scale u)).add (hb'.scale (u*v))
  refine (hx.change_value (by simp only [mul_zero,add_zero])).congr ?_
  intro p
  ring

theorem lift_square {c : ℝ} (hb : 0 < b) (i : Fin d)
    (hf : MemLp f 2 P) (hp : Mean P c (fun w => (f w)^2)) (u : ℝ) :
    Mean (P.prod (normalNoise d b)) (c+u^2*b) (fun p => (f p.1+u*p.2 i)^2) := by
  simp only [sq] at hp ⊢
  exact lift_pair hb i hf hf hp u u

theorem lift_mem (hb : 0 < b) (i : Fin d) (hf : MemLp f 2 P) (u : ℝ) :
    MemLp (fun p => f p.1+u*p.2 i) 2 (P.prod (normalNoise d b)) := by
  have := normalNoise_prob d hb
  exact (hf.comp_measurePreserving measurePreserving_fst).add
    (((normal_mem hb i).comp_measurePreserving measurePreserving_snd).const_mul u)

def heatSpeed (t : ℝ) : ℝ := Real.exp (-2*t)/scale t

def heatSlope (δ t h : ℝ) : ℝ :=
  h⁻¹ * (ratio (δ * scale t) (δ * scale (t+h)) - 1)

theorem heat_limit (hδ : 0 < δ) (ht : 0 < t) :
    Tendsto (heatSlope δ t) (𝓝[≠] (0:ℝ)) (𝓝 (heatSpeed t)) := by
  have hu := (scale_range ht).1
  have hb := mul_pos hδ hu
  have hd : HasDerivAt (fun s => ratio (δ * scale t) (δ * scale s)) (heatSpeed t) t := by
    apply ((((Chord.scale_ode t).const_mul δ).sqrt hb.ne').div_const
      (Real.sqrt (δ * scale t))).congr_deriv
    have h₁ := Real.sqrt_pos.mpr hb
    unfold heatSpeed
    field_simp
    rw [Real.sq_sqrt hb.le]
    unfold scale
    ring_nf
  unfold heatSlope
  simpa only [ratio_self hb,smul_eq_mul] using hd.tendsto_slope_zero

#print axioms lift_pair
#print axioms heat_limit

end Blur

end
end Landau.Sharp
