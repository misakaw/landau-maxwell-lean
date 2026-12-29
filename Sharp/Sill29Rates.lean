module
public import Sharp.Sill29Ties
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
open Hinge (Coefs)
variable {d : Data} {f : Frame} {w v : Coefs}

namespace Frame

variable (f : Frame)
def dB (j : ℝ) := (1-j)*f.S*f.B^2
def du (j : ℝ) := (1-j)*(f.s*f.B^2+2*f.S*f.B*f.u)
def dm (w : Coefs) := w .hotHeat+f.S*f.B*f.m
def dh (v : Coefs) :=
  v .hotHeat+(f.s*f.B+f.S*f.u)*f.m+f.S*f.B*f.h
def db (j : ℝ) (w : Coefs) := w .coldHeat+j*f.S*f.B*f.b
def dl (j : ℝ) (v : Coefs) :=
  v .coldHeat+j*((f.s*f.B+f.S*f.u)*f.b+f.S*f.B*f.l)

def raise (j : ℝ) (w : Coefs) (x : State q) :=
  f.dm w+f.dB j*f.N*tr x.C

def raise₁ (j : ℝ) (v : Coefs) (x : State q) :=
  f.dh v+(f.du j*f.N+f.dB j*f.n)*tr x.C+f.dB j*f.N*f.s*tr x.D

def pull (k : Fin (q+1)) (w : Coefs) (x : State q) : Mat (q+1) :=
  block k (f.raise (q:ℝ)⁻¹ w x) 0 (fun i j => f.db (q:ℝ)⁻¹ w*diag i j)
def pull₁ (k : Fin (q+1)) (v : Coefs) (x : State q) : Mat (q+1) :=
  block k (f.raise₁ (q:ℝ)⁻¹ v x) 0 (fun i j => f.dl (q:ℝ)⁻¹ v*diag i j)

def move (k : Fin (q+1)) (w v : Coefs) (x : State q) : Recursion.State (q+1) :=
  pack 0 0 0 0 (f.pull k w x) (f.pull₁ k v x)

theorem trC (x : State q) :
    tr (f.base 1 x) = (q:ℝ)*f.b-f.S*f.N*tr x.C := by
  simp only [tr,base,one_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp [diag,mul_comm (q:ℝ)]

theorem trD (x : State q) :
    tr (f.base₁ 1 x) = (q:ℝ)*f.l-(f.s*f.N+f.S*f.n)*tr x.C-f.S*f.N*f.s*tr x.D := by
  simp only [tr,base₁,one_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp [diag,mul_comm (q:ℝ)]

end Frame

theorem Ties.gap₀ (h : Ties d f) (x : State q) :
    f.N*gap d x = f.B*f.b-f.S*f.m-f.N*f.S*f.B*tr x.C := by
  rw [gap,h.L,mul_sub,h.H]
  ring

theorem inv_dim (q : ℕ) [NeZero q] : (q:ℝ)⁻¹*q = 1 :=
  inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne q))

#print axioms Ties.gap₀

end Sill
end
end Landau.Sharp
