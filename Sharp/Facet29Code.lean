module
public import Sharp.Facet29Datum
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

open Digits.Vector.Expr
def rangeS : Expr := Z*(1-8*W)

def z : Expr := 1-Y*rangeS/2-Y*(1-2*Y)*rangeS^2/6
def zd : Expr := -(Y/2)-Y*(1-2*Y)*rangeS/3
def c₀ : Expr := 1-5*Y*rangeS/3+(9*Y-2)*Y*rangeS^2/4
def c₀d : Expr := -(5*Y/3)+(9*Y-2)*Y*rangeS/2

def chart : Datum Pair :=
  ⟨⟨1,1,0⟩,⟨2,2,0⟩,⟨(2:Expr)/5,Quota.frac 2 5,0⟩,
   ⟨Y,Quota.frac 1 3,0⟩,⟨rangeS,Quota.frac 103 1000,0⟩,
   ⟨W,Quota.frac 1 8,0⟩,
   ⟨z,Quota.frac 104 100,Quota.frac 3 100000⟩,
   ⟨zd,Quota.frac 20 100,Quota.frac 8 10000⟩,
   ⟨c₀,Quota.frac 108 100,Quota.frac 7 100000⟩,
   ⟨c₀d,Quota.frac 68 100,Quota.frac 22 10000⟩⟩

def int (z : ℤ) := Expr.val z.toNat - Expr.val (-z).toNat
def side (upper : Bool) (w : Window) :=
  if upper then w.mid+(w.rad:ℤ) else w.mid-(w.rad:ℤ)
def line (upper : Bool) (w : Window) : Pair :=
  let a := side upper w
  let b := w.slope
  ⟨(int a+(6*Y-1)*int b)/600,Quota.frac (a.natAbs+b.natAbs) 600,0⟩

def gap (upper : Bool) (i : Index) :=
  let h := line upper (box i) * chart.den i
  if upper then h - chart.num i else chart.num i - h

def units (i : Index) : ℕ :=
  if i.val = 4 ∨ i.val = 5 ∨ i.val = 7 then 9 else 1

def diff (upper : Bool) (i : Index) :=
  (gap upper i).expr - Expr.val (units i)/1000

end Facet
end
end Landau.Sharp
