module
public import Sharp.TriPulse28Step
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriPulse
open Landau.Velocity.Atom Landau.Dynamics

variable {h q δ η t θ : ℝ}

open TriMoment TriMoment.Rotation
open HighLaw28 (phase angularFrequency)

variable {N : ℕ}

def drawMean (F : Outcomes N → ℂ) : ℂ :=
  (count N : ℂ)⁻¹ * ∑ a, F a

def prepend (j b c : Bool) (w : Outcomes N) : Outcomes (N+1) :=
  (Fin.cons c w.1,Fin.cons (j,b) w.2)

def peel (N : ℕ) : Outcomes (N+1) ≃ Bool × Bool × Bool × Outcomes N where
  toFun w := ((w.2 0).1,(w.2 0).2,w.1 0,(fun i => w.1 i.succ),(fun i => w.2 i.succ))
  invFun w := prepend w.1 w.2.1 w.2.2.1 w.2.2.2
  left_inv w := by
    apply Prod.ext <;> funext i <;> cases i using Fin.cases <;> rfl
  right_inv w := by rfl

theorem count_step (N : ℕ) : count (N+1) = 8*count N := by
  unfold count
  rw [Fintype.card_congr (peel N)]
  simp only [Fintype.card_prod,Fintype.card_bool]
  ring

theorem mean_step (F : Outcomes (N+1) → ℂ) :
    drawMean F =
      half fun j => half fun b => half fun c =>
        drawMean fun a : Outcomes N => F (prepend j b c a) := by
  classical
  have hs : ∑ a, F a = ∑ p : Bool × Bool × Bool × Outcomes N,
      F (prepend p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    Fintype.sum_equiv (peel N) F (fun p => F ((peel N).symm p))
      (fun a => congrArg F ((peel N).left_inv a).symm)
  rw [drawMean,hs,count_step]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,half,drawMean,
    Nat.cast_mul,Nat.cast_ofNat,mul_inv_rev]
  ring

theorem mean_decode (F : Outcomes N → ℂ) :
    drawMean F = ∑ i, (chance N i:ℂ) * F (decode N i) := by
  have he : ∑ i, F (decode N i) = ∑ a, F a :=
    Fintype.sum_equiv (decode N) _ _ (fun _ => rfl)
  unfold chance
  rw [← Finset.mul_sum,he,Complex.ofReal_inv,Complex.ofReal_natCast]
  rfl

theorem mean_const (N : ℕ) (z : ℂ) : drawMean (fun _ : Outcomes N => z) = z := by
  rw [mean_decode,← Finset.sum_mul,← Complex.ofReal_sum,chance_sum,Complex.ofReal_one,one_mul]

theorem mean_mul (r : ℂ) (F : Outcomes N → ℂ) :
    drawMean (fun a => r*F a) = r*drawMean F := by
  rw [drawMean,← Finset.mul_sum,drawMean]
  ring

#print axioms mean_step
#print axioms mean_decode

end TriPulse
end
end Landau.Sharp
