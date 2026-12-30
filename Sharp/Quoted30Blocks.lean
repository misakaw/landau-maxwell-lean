module
public import Sharp.Ledger29Quote
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Quoted
variable {d : ℕ}

open Sill (Frame State)
open Quarry (bill read meanParts covParts pk pv pa pg pw pt pz pj arr)
open SingleAxis (block join)
open Ledger (quoteAt)
open scoped Matrix
variable {q : ℕ} (f : Frame) (k : Fin (q+1)) (x : State q)

theorem precision :
    block k ((1-f.S*f.N*Sill.tr x.C)/f.m)
      (fun i => -(f.N/f.m)*x.R i)
      (fun i j => Sill.diag i j+(f.N*f.B/f.m)*x.C i j) =
    block k (pk (quoteAt f) x) (pv (quoteAt f) x) (arr (pa (quoteAt f) x)) := by
  have h₁ : (1-f.S*f.N*Sill.tr x.C)/f.m = pk (quoteAt f) x := by
    change _ = 1/f.m + -(f.S*f.N/f.m)*Sill.tr x.C
    ring
  have h₂ : (fun i j => Sill.diag i j+(f.N*f.B/f.m)*x.C i j) =
      arr (pa (quoteAt f) x) := by
    funext i j
    rw [Quarry.arr_at,pa,Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul]
    rfl
  rw [h₁,h₂]
  rfl

theorem shifted (c : ℝ) :
    join k (c*(f.s*x.H-(2/5)*x.F)) (fun i => c*f.s*x.J i) =
      join k (c*pz (quoteAt f) x) (c • pj (quoteAt f) x) := by
  have h₁ : f.s*x.H-(2/5)*x.F = pz (quoteAt f) x := by
    change _ = f.s*x.H+(-(2/5))*x.F
    ring
  have h₂ : (fun i => c*f.s*x.J i) = c • pj (quoteAt f) x := by
    funext i
    exact mul_assoc _ _ _
  rw [h₁,h₂]

theorem tangent (hl : f.l = 0) :
    Hinge.corrected k (2/5) 0 (f.main k 1 x) (f.tangent k 1 x) =
      block k (pg (quoteAt f) x) (pw (quoteAt f) x) (arr (pt (quoteAt f) x)) := by
  have h₁ : f.top₁ 1 x - 2*(2/5)*f.top 1 x = pg (quoteAt f) x := by
    rw [Frame.top₁,Frame.top]
    change _ = f.h-2*(2/5)*f.m +
      (f.u*f.N+f.B*f.n-2*(2/5)*f.B*f.N)*Sill.tr x.C +
        (f.B*f.N*f.s)*Sill.tr x.D
    ring
  have h₂ : (fun i => f.side₁ x i-((2:ℝ)/5+0)*f.side x i) = pw (quoteAt f) x := by
    funext i
    rw [Frame.side₁,Frame.side]
    change _ = (f.n-(2/5)*f.N)*x.R i+(f.N*f.s)*x.U i
    ring
  have h₃ : (fun i j => f.base₁ 1 x i j - 2*0*f.base 1 x i j) = arr (pt (quoteAt f) x) := by
    funext i j
    rw [Frame.base₁,hl]
    change _ = -(f.s*f.N+f.S*f.n)*x.C i j + -(f.S*f.N*f.s)*x.D i j
    ring
  rw [Aperture.corrected_main_tangent_block,h₁,h₂,h₃]

#print axioms precision
#print axioms shifted
#print axioms tangent

end Quoted
end
end Landau.Sharp
