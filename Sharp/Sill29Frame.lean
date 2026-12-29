module
public import Sharp.Sill29State
public import Sharp.SingleAxis29Parts
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Sill
variable {d : ℕ}

open LatticeFlow (Bounded Coeff Motion Expansion Regular poly)
variable {q : ℕ} {i j u : Fin q} {a b c t : ℝ}
open SingleAxis (join join_hot join_cold block block_hh block_hc block_ch block_cc)
open Recursion (Index pack)
open Flex (Mat)
variable {k : Fin (q+1)} {x : State q}
/-- Scalars in the reconstruction. The dotted quantities are derivatives
with respect to the endpoint parameter. They do not differentiate the
interpolation time. -/
structure Frame where
  S : ℝ
  s : ℝ
  B : ℝ
  u : ℝ
  N : ℝ
  n : ℝ
  m : ℝ
  h : ℝ
  b : ℝ
  l : ℝ

namespace Frame
variable (f : Frame)
def top (e : ℝ) (x : State q) := e*f.m+f.B*f.N*tr x.C
def side (x : State q) (i : Fin q) := f.N*x.R i
def base (e : ℝ) (x : State q) (i j : Fin q) := e*f.b*diag i j-f.S*f.N*x.C i j
def top₁ (e : ℝ) (x : State q) :=
  e*f.h+(f.u*f.N+f.B*f.n)*tr x.C+f.B*f.N*f.s*tr x.D
def side₁ (x : State q) (i : Fin q) := f.n*x.R i+f.N*f.s*x.U i
def base₁ (e : ℝ) (x : State q) (i j : Fin q) :=
  e*f.l*diag i j-(f.s*f.N+f.S*f.n)*x.C i j-f.S*f.N*f.s*x.D i j

def main (k : Fin (q+1)) (e : ℝ) (x : State q) :=
  block k (f.top e x) (f.side x) (f.base e x)
def tangent (k : Fin (q+1)) (e : ℝ) (x : State q) :=
  block k (f.top₁ e x) (f.side₁ x) (f.base₁ e x)

def piece (k : Fin (q+1)) (c e : ℝ) (x : State q) : Recursion.State (q+1) :=
  pack e 0 (join k (c*x.F) (fun i => c*x.G i))
    (join k (c*f.s*x.H) (fun i => c*f.s*x.J i)) (f.main k e x) (f.tangent k e x)

theorem base_symm (e : ℝ) (x : State q) (i j : Fin q) :
    f.base e x i j = f.base e x j i := by
  rw [base,base,diag_symm i j,x.cSymm i j]

theorem base₁_symm (e : ℝ) (x : State q) (i j : Fin q) :
    f.base₁ e x i j = f.base₁ e x j i := by
  rw [base₁,base₁,diag_symm i j,x.cSymm i j,x.dSymm i j]

theorem init (hm : f.m=0) (hh : f.h=0) (hb : f.b=0) (hl : f.l=0)
    (k : Fin (q+1)) (c : ℝ) (g : Fin q → ℝ) :
    f.piece k c 1 (start g) = Recursion.beginAt (join k 0 (fun i => c*g i)) := by
  have h0 : join k 0 0 = 0 := by
    funext i
    rcases Fin.eq_self_or_eq_succAbove k i with rfl|⟨j,rfl⟩
    · exact join_hot _ _ _
    · exact join_cold _ _ _ _
  have hv : f.side (start g) = 0 := by funext i; simp [side,start]
  have hv₁ : f.side₁ (start g) = 0 := by funext i; simp [side₁,start]
  have hu : f.base 1 (start g) = 0 := by funext i j; simp [base,start,hb]
  have hu₁ : f.base₁ 1 (start g) = 0 := by funext i j; simp [base₁,start,hl]
  have ht : f.top 1 (start g) = 0 := by simp [top,start,tr,hm]
  have ht₁ : f.top₁ 1 (start g) = 0 := by simp [top₁,start,tr,hh]
  rw [piece,main,tangent,hv,hv₁,ht,ht₁,hu,hu₁,SingleAxis.block_zero]
  simp only [Recursion.beginAt,start,Pi.zero_apply,mul_zero]
  rw [show (fun _ : Fin q => (0:ℝ)) = 0 from rfl,h0]

#print axioms init
end Frame

end Sill
end
end Landau.Sharp
