module
public import Sharp.SplitHeat29WingExact
public import Sharp.PeakReduce28Iterate
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Arc
open Turn Two Landau.Velocity.Walk BeamModel Rectangle
variable {t s j c g a h z u k L : ℝ}
open Landau.Paper Landau.Paper.TwoBeamAudit
variable {i : Fin d} {b : ℝ}

def thinSpot (d : ℕ) (b t E : ℝ) : Prop :=
  0 < t ∧ scale t ∈ Ioo (8*b/(d:ℝ)) (1/10-8*b/(d:ℝ)) ∧
    E ∈ Ioo b ((d:ℝ)/320) ∧ 8*E < (d:ℝ)*scale t*(1-10*scale t)

theorem narrow {E : ℝ} (hd : 2 ≤ d) (ht : 0 < t) (he : b < E)
    (hp : 8*E < (d:ℝ)*scale t*(1-10*scale t)) : thinSpot d b t E := by
  have h : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hl : 8*b/(d:ℝ) < scale t := by
    rw [div_lt_iff₀ h]
    linarith only [hp,he,mul_nonneg h.le (sq_nonneg (scale t))]
  have hu : scale t < 1/10-8*b/(d:ℝ) := by
    rw [lt_sub_comm,div_lt_iff₀ h]
    linarith only [hp,he,mul_nonneg h.le (sq_nonneg (10*scale t-1))]
  have hE : E < (d:ℝ)/320 := by
    linarith only [hp,mul_nonneg h.le (sq_nonneg (20*scale t-1))]
  exact ⟨ht,⟨hl,hu⟩,⟨he,hE⟩,hp⟩

theorem short_time (hs : scale t < 1/10) : t ≤ 1/5 := by
  have h : (1+2*t)*(1-scale t) ≤ 1 := by
    rw [scale,sub_sub_cancel,neg_mul,Real.exp_neg,← div_eq_mul_inv,
      div_le_one (Real.exp_pos _),add_comm]
    exact Real.add_one_le_exp _
  by_contra! h'
  linarith only [h,mul_lt_mul_of_pos_left
    (show 9/10 < 1-scale t by linarith only [hs])
    (show 0 < 1+2*t by linarith only [h']),h']

theorem coordinate (hd : 2 ≤ d) (hn : Standard μ) (i : Fin d) :
    Thin.transverse μ (e i) = order d*diffusivity μ i := by
  rw [Thin.transverse_eq hn.normalized]
  simp only [vdot_basis_left]
  rw [diffusivity,mul_div_cancel₀ _ (order_pos hd).ne',Velocity.diagonal,rawMoment]
  simp only [sq]

theorem locate (hd : 4 ≤ d) :
    ∃ b > (0:ℝ), ∀ ξ : Curve d, MomentFlow ξ → ∀ t, 0 < t → scale t < 1/10 →
      (d:ℝ)+1 < ScaledD ξ t → ∀ i : Fin d,
      MinDiffusion (ξ 0) (diffusivity (ξ 0) i) →
        thinSpot d b t (order d*diffusivity (ξ 0) i) := by
  obtain ⟨b,hb,h⟩ := Peak.Fixed.close hd
  refine ⟨b,hb,?_⟩
  intro ξ hv t ht hs hx i hi
  refine narrow hv.dim ht ?_
    (lt_of_not_ge fun he => hx.not_ge (Wing.flow hd hv ht hs.le hi he))
  by_contra! he
  have hn := hv.normal 0 le_rfl
  rw [← coordinate hv.dim hn i] at he
  have hu := h ξ hv.toWeak hn.normalized (e i) (basis_r2 i) he t ⟨ht,short_time hs⟩
  linarith only [hx,hu,positive ht]

def finiteTest [NeZero d] (E : Experiment d) (b : ℝ) : Prop :=
  ∀ m : ℕ, m ≤ d+d*(d+1)/2+1 → ∀ B : Cloud (Fin m) d, Standard B.start →
    ∀ i : Fin d, MinDiffusion B.start (diffusivity B.start i) →
      ∀ t, thinSpot d b t (order d*diffusivity B.start i) →
        ScaledD (E.pathLaw B.start) t ≤ (d:ℝ)+1

#print axioms locate

end Arc

end SplitHeat
end Dual
end
end Landau.Sharp
