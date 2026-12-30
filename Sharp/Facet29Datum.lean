module
public import Sharp.Facet29Pair
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Facet

open Crate (Quota)
open Digits.Vector (Expr)
open Quarry (Index Param)
open Market (Window box)
variable {j t v r s : ℝ}

structure Datum (K : Type) where
  one : K
  two : K
  a : K
  j : K
  s : K
  v : K
  Z : K
  Zd : K
  C₀ : K
  C₀d : K

namespace Datum
variable {K : Type} [Add K] [Sub K] [Mul K] [Neg K] (m : Datum K)

def n := m.one + m.j
def b := m.one - m.j
def u := m.one - m.s * m.Z
def ud := -m.Z - m.s * m.Zd
def B := m.one - m.b * m.s
def Bd := -m.b
def R := m.Z - m.n * m.s * m.C₀
def Rd := m.Zd - m.n * (m.C₀ + m.s * m.C₀d)
def C := m.C₀ + m.v * m.Z * m.R
def Cd := m.C₀d + m.v * (m.Zd * m.R + m.Z * m.Rd)
def A := m.Z - m.j * m.s * m.C
def Ad := m.Zd - m.j * (m.C + m.s * m.Cd)
def J := m.A * m.B
def Jd := m.Ad * m.B + m.A * m.Bd
def G := m.B * m.C
def E := m.u * m.B * m.J * m.J
def F := m.one - m.n * m.v * m.s * m.Z
def N := m.F * m.u * m.u
def Nd := m.n * m.v * m.ud * m.u * m.u + m.F * m.two * m.u * m.ud
def CJ := m.Cd * m.J - m.C * m.Jd
def NJ := m.Nd * m.J - m.N * m.Jd
def NBJ := m.Nd * (m.B * m.J) - m.N * (m.Bd * m.J + m.B * m.Jd)

def num : Index → K
  | 0 => m.B * m.J
  | 1 => -(m.B * m.s * m.N)
  | 2 => -(m.B * m.N)
  | 3 => m.N
  | 4 => m.B * m.B * m.CJ - m.two * m.a * m.C * m.u * m.B * m.J
  | 5 => m.NBJ - m.two * m.a * m.N * m.u * m.J
  | 6 => m.N * m.B * m.J
  | 7 => m.B * m.B * m.NJ - m.a * m.N * m.u * m.B * m.J
  | 8 => m.N * m.B * m.B * m.J
  | 9 => -(m.B * m.B * (m.N * m.J + m.s * m.NJ))
  | 10 => -(m.s * m.N * m.B * m.B * m.J)
  | 11 => m.B
  | 12 => -(m.a * m.u)

def den (i : Index) := if i.val < 4 then m.G else if i.val < 11 then m.E else m.u

end Datum

def exactData (j s v Z Zd C₀ C₀d : ℝ) : Datum ℝ :=
  ⟨1, 2, 2/5, j, s, v, Z, Zd, C₀, C₀d⟩

def params (m : Datum ℝ) (i : Index) := m.num i/m.den i

structure Matching (j₀ t₀ v₀ : ℝ) (c : Datum Pair) (m : Datum ℝ) : Prop where
  one : Pair.Tracks j₀ t₀ v₀ c.one m.one
  two : Pair.Tracks j₀ t₀ v₀ c.two m.two
  a : Pair.Tracks j₀ t₀ v₀ c.a m.a
  j : Pair.Tracks j₀ t₀ v₀ c.j m.j
  s : Pair.Tracks j₀ t₀ v₀ c.s m.s
  v : Pair.Tracks j₀ t₀ v₀ c.v m.v
  Z : Pair.Tracks j₀ t₀ v₀ c.Z m.Z
  Zd : Pair.Tracks j₀ t₀ v₀ c.Zd m.Zd
  C₀ : Pair.Tracks j₀ t₀ v₀ c.C₀ m.C₀
  C₀d : Pair.Tracks j₀ t₀ v₀ c.C₀d m.C₀d

end Facet
end
end Landau.Sharp
