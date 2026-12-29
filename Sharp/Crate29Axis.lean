module
public import Sharp.Crate29Curve
public import Sharp.Crate29Tube
public import Sharp.Splice29Edge
public import Sharp.Splice29Book
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Crate

open Splice (ID Edge Letter letter applyRow)
open Sill (Data)
open Digits

def config : Config := ⟨2^256,22⟩
def radius : ℝ := 103/1000
def limit : Quota := Quota.frac 103 1000
def third : Quota := Quota.frac 1 3

/-- Write t=Sr. The tabulated powers are one more than the degree
in r after extracting the dependence on t. -/
def grade : Letter → ℕ
  | .S | .L => 0
  | .B | .L₁ => 1
  | .B₁ | .H => 2
  | .H₁ => 3

def normalized (d : Data) (r : ℝ) (l : Letter) := r * letter d l / r^grade l

def axis : Letter → Curve
  | .S => ⟨1000,[0],[103],[0],[0]⟩
  | .B => ⟨216000000000,[216000000000],[18540000000,-3708000000],[1591350000,-636540000,63654000],[136590875,-81954525,16390905,-1092727]⟩
  | .B₁ => ⟨324000000000,[270000000000,-54000000000],[46350000000,-18540000000,1854000000],[5967562500,-3580537500,716107500,-47740500],[682954375,-546363500,163909050,-21854540,1092727]⟩
  | .L => ⟨36000000000,[0],[3708000000],[318270000,-63654000],[27318175,-10927270,1092727]⟩
  | .L₁ => ⟨54000000000,[54000000000],[9270000000,-1854000000],[1193512500,-477405000,47740500],[136590875,-81954525,16390905,-1092727]⟩
  | .H => ⟨864000000000,[864000000000],[66744000000,-22248000000],[5856168000,-2800776000,509232000],[519045325,-323447192,90696341,-10927270]⟩
  | .H₁ => ⟨1080000000000,[810000000000,-270000000000],[142140000000,-67980000000,12360000000],[18897281250,-11775990000,3302051250,-397837500],[2230255807,-1730879568,623947117,-124570878,10927270]⟩

def toll : Letter → ℕ
  | .S => 0
  | .B | .L | .H => 2
  | .B₁ | .L₁ => 9
  | .H₁ => 12

def charge (l : Letter) := Quota.frac (toll l*103^4) (1000^4)

theorem charge_val (l : Letter) : (charge l).val = (toll l:ℝ)*radius^4 := by
  rw [charge,Quota.val_frac _ (by decide),Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  norm_num [radius]
  ring

def tube (l : Letter) : Tube :=
  let p := (axis l).code config
  ⟨p,p.size config 4,charge l⟩

theorem check_letter (l : Letter) : ((axis l).code config).check config 4 0 = true := by
  cases l <;> decide +kernel

structure Envelope (x y r : ℝ) (d : Data) : Prop where
  xbound : |x| ≤ 1
  low : 0 ≤ y
  high : y ≤ 1
  time : 0 < r
  letter : ∀ l, |normalized d r l - (axis l).val x y| ≤ (toll l:ℝ)*radius^4*y^4

theorem Envelope.hit {x y r : ℝ} {d : Data} (h : Envelope x y r d) (l : Letter) :
    Tube.Hit config x y (tube l) (normalized d r l) := by
  have hp := (axis l).fit config x y
  refine ⟨_,hp,hp.top h.xbound h.low h.high (check_letter l),?_⟩
  change _ ≤ (charge l).val * _
  rw [charge_val]
  exact h.letter l

#print axioms Envelope.hit

end Crate
end
end Landau.Sharp
