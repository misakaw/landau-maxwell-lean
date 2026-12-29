module
public import Sharp.Pack29Paid
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Axial.Box
open Set
variable {p : Box} {a : ℝ}

def top (p : Box) := p.A/(p.L*p.K)
def side (p : Box) := p.C/(p.L*p.D)
def axial (p : Box) := p.n*(p.P-p.s*p.K)/(p.u*p.K)
def trans (p : Box) := p.n*p.R/(p.u*p.D)
def Y (p : Box) := p.h/(p.L*p.K*p.D)
def incidence (p : Box) (a : ℝ) := p.V a/(p.L*p.M*p.l a)
def X (p : Box) := p.s/(2*p.u)
def c (p : Box) := 1/p.u
def aH (p : Box) := p.s^2*(2*p.y-p.s)
def aC (p : Box) := p.s*(p.y/p.U-p.X)
def da (p : Box) := 2*p.u*p.s*(4*p.y-3*p.s)
def db (p : Box) := 2*p.y/p.U-4*p.X-2*p.aC

theorem y_eq (hp : p.Good) : p.c/2+p.side-p.top = p.Y := by
  have hl := hp.L_pos
  have hd := hp.D_pos
  have hk := hp.K_pos
  have hu := hp.u_pos
  unfold c side top Y h
  field_simp
  unfold L
  ring

theorem heat_eq (hp : p.Good) : p.aH-p.aC = p.s*p.y*p.v/p.L := by
  have hu := hp.u_pos
  have hU := hp.U_pos
  unfold aH aC X v L
  field_simp
  unfold s
  ring

theorem top_eq (hp : p.Good) : p.axial+p.aH/(p.s^2*p.K) = p.top := by
  have hu := hp.u_pos
  have hU := hp.U_pos
  have hs := hp.s_pos
  have hk := hp.K_pos
  unfold axial aH top A L
  field_simp
  unfold s
  ring

theorem side_eq (hp : p.Good) : p.trans+p.aC/(p.s*p.D) = p.side := by
  have hu := hp.u_pos
  have hU := hp.U_pos
  have hs := hp.s_pos
  have hd := hp.D_pos
  unfold trans aC X side C L
  field_simp
  unfold s
  ring

#print axioms y_eq
#print axioms heat_eq
#print axioms top_eq
#print axioms side_eq
end Axial.Box

end
end Landau.Sharp.Digits.Vector
