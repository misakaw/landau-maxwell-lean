module
public import Sharp.Arc28Regular
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open AngleMix

variable {n : ℕ}

theorem Sym.Pos.trace_lower {P : Sym} (hp : P.Pos) (X Y : ℝ) :
    X^2+Y^2 ≤ (P.a+P.c)*P.prec.form X Y := by
  have he : P.prec.form X Y = P.adj.form X Y / P.det := by
    unfold Sym.prec Sym.times Sym.form
    ring
  rw [he,← mul_div_assoc,le_div_iff₀ hp.2]
  simp only [Sym.form,Sym.adj,Sym.det]
  linarith only [sq_nonneg (P.c*X-P.b*Y),sq_nonneg (P.a*Y-P.b*X)]

theorem local_finite_bound {F : ℝ → Fin n → ℝ} (h : ∀ i, ContinuousAt (fun r => F r i) x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ r in 𝓝 x, ∀ i, F r i ≤ C := by
  let C := 1+∑ i, |F x i|
  refine ⟨C,le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => abs_nonneg _)),?_⟩
  apply eventually_all.mpr
  intro i
  have he := Finset.single_le_sum (f:=fun j => |F x j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hi : F x i < C := lt_add_of_pos_of_le zero_lt_one ((le_abs_self _).trans he)
  exact (h i).eventually (ge_mem_nhds hi)

theorem closed_radius {p : ℝ → Prop} (h : ∀ᶠ r in 𝓝 x, p r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Icc (x-ε) (x+ε), p r := by
  obtain ⟨ε,he,hh⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε/2,half_pos he,fun r hr => hh ?_⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [hr.1,hr.2,he]

theorem local_uniform {P : ℝ → Fin n → Sym} {Y : ℝ → Fin n → Point2}
    (hp : ∀ i, (P x i).Pos) (hs : ∀ i, TensorSmooth x (fun r => P r i))
    (hy : ∀ i, ContinuousAt (fun r => Y r i) x) :
    ∃ ε δ C : ℝ, 0 < ε ∧ 0 < δ ∧ 1 ≤ C ∧ ∀ r ∈ Icc (x-ε) (x+ε), ∀ i,
      (P r i).Pos ∧ δ ≤ (P r i).det ∧ |(P r i).a|+|(P r i).b|+|(P r i).c|+‖Y r i‖ ≤ C := by
  let F := fun r i => |(P r i).a|+|(P r i).b|+|(P r i).c|+‖Y r i‖
  have hf (i : Fin n) : ContinuousAt (fun r => F r i) x :=
    ((((hs i).a.continuousAt.abs.add (hs i).b.continuousAt.abs).add
      (hs i).c.continuousAt.abs).add (hy i).norm)
  have hd (i : Fin n) : ContinuousAt (fun r => 1/(P r i).det) x :=
    continuousAt_const.div (hs i).det.continuousAt (hp i).2.ne'
  obtain ⟨C,hc,h₁⟩ := local_finite_bound hf
  obtain ⟨D,hd',h₂⟩ := local_finite_bound (F:=fun r i => 1/(P r i).det) hd
  have ht := zero_lt_one.trans_le hd'
  have hu : ∀ᶠ r in 𝓝 x, ∀ i, (P r i).Pos :=
    eventually_all.mpr fun i => (hs i).eventually_pos (hp i)
  obtain ⟨ε,he,hh⟩ := closed_radius ((hu.and h₁).and h₂)
  refine ⟨ε,1/D,C,he,one_div_pos.mpr ht,hc,fun r hr i => ?_⟩
  obtain ⟨⟨ha,hb⟩,hk⟩ := hh r hr
  refine ⟨ha i,?_,hb i⟩
  rw [div_le_iff₀ ht,mul_comm]
  exact (div_le_iff₀ (ha i).2).mp (hk i)

#print axioms Sym.Pos.trace_lower
#print axioms local_uniform

end Arc

end
end Landau.Sharp
