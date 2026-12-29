module
public import Sharp.Sill29Rates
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

variable {p : ℝ → Frame} {r y : ℝ}

structure Moves (p : ℝ → Frame) (r y : ℝ) (w v : Coefs) : Prop where
  S : HasDerivAt (fun t => (p t).S) 0 r
  s : HasDerivAt (fun t => (p t).s) 0 r
  B : HasDerivAt (fun t => (p t).B) ((p r).dB y) r
  u : HasDerivAt (fun t => (p t).u) ((p r).du y) r
  N : HasDerivAt (fun t => (p t).N) 0 r
  n : HasDerivAt (fun t => (p t).n) 0 r
  m : HasDerivAt (fun t => (p t).m) ((p r).dm w) r
  h : HasDerivAt (fun t => (p t).h) ((p r).dh v) r
  b : HasDerivAt (fun t => (p t).b) ((p r).db y w) r
  l : HasDerivAt (fun t => (p t).l) ((p r).dl y v) r

namespace Moves
variable (h : Moves p r y w v) (x : State q) (i j : Fin q)
include h

theorem top :
    HasDerivAt (fun t => (p t).top 1 x) ((p r).raise y w x) r := by
  simpa only [Frame.top,Frame.raise,one_mul,mul_zero,add_zero] using!
    h.m.add ((h.B.mul h.N).mul_const (tr x.C))

theorem side :
    HasDerivAt (fun t => (p t).side x i) 0 r := by
  simpa only [Frame.side,zero_mul] using h.N.mul_const (x.R i)

theorem base :
    HasDerivAt (fun t => (p t).base 1 x i j) ((p r).db y w*diag i j) r := by
  simpa only [Frame.base,one_mul,mul_zero,zero_mul,sub_zero,add_zero] using!
    (h.b.mul_const (diag i j)).sub ((h.S.mul h.N).mul_const (x.C i j))

theorem top₁ :
    HasDerivAt (fun t => (p t).top₁ 1 x) ((p r).raise₁ y v x) r := by
  simpa only [Frame.top₁,Frame.raise₁,one_mul,mul_zero,add_zero] using!
    (h.h.add (((h.u.mul h.N).add (h.B.mul h.n)).mul_const (tr x.C))).add
      (((h.B.mul h.N).mul h.s).mul_const (tr x.D))

theorem side₁ :
    HasDerivAt (fun t => (p t).side₁ x i) 0 r := by
  simpa only [Frame.side₁,zero_mul,mul_zero,add_zero] using!
    (h.n.mul_const (x.R i)).add ((h.N.mul h.s).mul_const (x.U i))

theorem base₁ :
    HasDerivAt (fun t => (p t).base₁ 1 x i j) ((p r).dl y v*diag i j) r := by
  simpa only [Frame.base₁,one_mul,mul_zero,zero_mul,sub_zero,add_zero] using!
    ((h.l.mul_const (diag i j)).sub
      (((h.s.mul h.N).add (h.S.mul h.n)).mul_const (x.C i j))).sub
        (((h.S.mul h.N).mul h.s).mul_const (x.D i j))

theorem speed (c g : ℝ) :
    HasDerivAt (fun t => c*(p t).s*g) 0 r := by
  simpa only [mul_zero,zero_mul] using (h.s.const_mul c).mul_const g

#print axioms base₁
end Moves

end Sill
end
end Landau.Sharp
