module
public import Sharp.Beam28Control
public import Sharp.Beam28ODE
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

namespace Three

open Axial

theorem row (ht : 0 < t) (hb : timeX t ≤ 13/50) :
    Row (order 3) (thermalFactor 3 t) (retained 3 t) (timeX t)
      (P3 (timeX t)) (Q3 (timeX t)) (dP3 (timeX t)) (dQ3 (timeX t)) (1/6) := by
  have he : order 3 = 2 := by norm_num [order]
  have hR : thermalFactor 3 t = Axial.r (timeX t)^6 := by
    rw [thermalFactor,Axial.r,timeX,sub_sub_cancel,← Real.exp_natCast_mul]
    congr 1
    norm_num [relaxationRate,he]
  have hT : retained 3 t = Axial.r (timeX t)^5 := by
    rw [retained,Axial.r,timeX,sub_sub_cancel,← Real.exp_natCast_mul]
    congr 1
    norm_num [Chord.damp,he]
  rw [he,hR,hT]
  exact row3 (timeX_pos ht) hb

theorem charges {μ : Measure (Space 3)} {k : Fin 3} (h : AxialData μ k)
    (hs : Standard μ) (ht : 0 < t) (hb : timeX t ≤ 13/50) :
    Charges μ (star k) t (axis k (P3 (timeX t)) (Q3 (timeX t))) := by
  have hh (s : ℝ) (hs' : s ∈ Ioc 0 t) := row hs'.1 ((timeX_mono hs'.2).trans hb)
  exact h.charges (by decide) hs ht.le
    (P:=fun u => P3 (timeX u)) (Q:=fun u => Q3 (timeX u))
    (by simp [P3,timeX]) (by simp [Q3,timeX]) derivativeP3 derivativeQ3
    (fun s hs' => (hh s hs').first.le) (fun s hs' => (hh s hs').second.le)

theorem earlier {ι : Type*} [Fintype ι] {A : Cloud ι 3} {k : Fin 3} {ν : Curve 3}
    (hv : MomentFlow ν) (he : ν 0 = A.start) (h : AxialData A.start k) (hr : Rich A.start)
    (ht : 0 < t) (hb : timeX t ≤ 13/50) : ScaledD ν t ≤ 4 := by
  have hs : Standard A.start := he ▸ hv.normal 0 le_rfl
  have hx := timeX_pos ht
  have hp : 0 < P3 (timeX t) := mul_pos (pow_pos hx 4) (envelopeP3_pos hx.le hb)
  have hq : 0 < Q3 (timeX t) := mul_pos (pow_pos hx 3) (envelopeW3_pos hx.le hb)
  have hu := h.at_row hv he ht hr (charges h hs ht hb) hp hq
    (by norm_num : (0:ℝ) < 1/6) (by norm_num) (row ht hb)
  norm_num at hu
  exact hu

#print axioms earlier

end Three

end Dual

end
end Landau.Sharp
