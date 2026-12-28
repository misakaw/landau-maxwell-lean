module
public import Sharp.TriMoment28Expr
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Sparse

/-- Input to the polynomial statistics. The same formulas serve for
symbolic evaluation and for a real state. -/
structure Input (R : Type) where
  c : ℕ → R
  power : ℕ → R
  var : ℕ → R

def raw : Input Expr := ⟨Expr.val, Expr.clock, Expr.atom⟩
def realAt (q : ℝ) (w : Vars) : Input ℝ := ⟨Nat.cast,(q^·),w⟩

namespace Input
variable {R : Type} [Add R] [Mul R] [Sub R] [Neg R] (A : Input R)

def u := A.power 4
def s := A.c 1 - A.u
def speed := A.c 4*A.u*(A.c 1-A.power 1)
def mid4 := A.c 4*A.s - (A.u - A.power 12)

def sym (n i j : ℕ) : R :=
  match i,j with
  | 0,0 => A.var n
  | 0,1 | 1,0 => A.var (n+1)
  | 0,_ | _,0 => A.var (n+2)
  | 1,1 => A.var (n+3)
  | 1,_ | _,1 => A.var (n+4)
  | _,_ => -A.var n - A.var (n+3)

def cov (i j : ℕ) :=
  if i = j then A.s + A.sym 6 i j else A.sym 6 i j

def vel (i j : ℕ) :=
  if i = j then A.speed + A.sym 0 i j else A.sym 0 i j

def chord4 (i j : ℕ) :=
  if i = j then A.mid4 - A.c 4*A.sym 6 i j else -(A.c 4*A.sym 6 i j)

def correction (i : ℕ) :=
  if i = 0 then A.c 8 - A.s else A.c 4 - A.c 4*A.s

def gamma (i j : ℕ) :=
  A.c 8 * A.s * A.vel i j - A.speed*(A.correction i+A.correction j)*A.cov i j

def limitDiag (i : ℕ) :=
  if i = 0 then A.c 2*A.s*A.s else A.s*(A.c 8 + A.c 8*A.s)

def difference (i j : ℕ) :=
  A.s*A.speed*((if i = j then A.limitDiag i else A.c 0)-A.c 8*A.cov i j)

def after (B : ℕ → ℕ → R) (i j : ℕ) :=
  B i 0*A.chord4 0 j + B i 1*A.chord4 1 j + B i 2*A.chord4 2 j

def part (B C : ℕ → ℕ → R) (i : ℕ) :=
  A.after B i 0*A.after C 0 i + A.after B i 1*A.after C 1 i + A.after B i 2*A.after C 2 i

def product (B C : ℕ → ℕ → R) :=
  A.part B C 0 + A.part B C 1 + A.part B C 2

def gammaSq := A.product A.gamma A.gamma
def cross := A.product A.gamma A.difference
def diffSq := A.product A.difference A.difference
def trace2 := A.s*(A.mid4 + A.c 2*A.var 6)
def trace4 := A.trace2*A.trace2

def hotColumn (i : ℕ) :=
  if i = 0 then
    A.c 8*A.s*(A.var 3+A.speed) - A.speed*A.correction 0*(A.var 0-A.u)
  else A.c 8*A.s*A.var (i+3) - A.speed*A.correction i*A.var i

def coldColumn (i : ℕ) :=
  if i = 0 then
    A.c 8*A.s*A.var 3 - A.speed*(A.c 4-A.s)*A.var 0
  else A.s*(A.c 8*A.var (i+3) + A.c 4*A.speed*A.var i)

def applyChord (V : ℕ → R) (i : ℕ) :=
  A.chord4 i 0*V 0 + A.chord4 i 1*V 1 + A.chord4 i 2*V 2

def quadratic (V : ℕ → R) :=
  V 0*A.applyChord V 0 + V 1*A.applyChord V 1 + V 2*A.applyChord V 2

def hot := A.c 3*A.quadratic A.hotColumn
def cold := A.c 2*A.s*A.quadratic A.coldColumn
def angle := A.s*A.quadratic A.var
def direct :=
  let h := A.c 8*A.s*A.var 3 - A.speed*(A.c 4-A.c 5*A.s)*A.var 0
  A.c 2*h*h
def fourth := A.c 4*A.var 0*A.var 0*A.var 0*A.var 0

end Input

end
end Landau.Sharp.TriMoment
