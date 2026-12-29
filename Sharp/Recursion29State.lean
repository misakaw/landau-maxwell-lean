module
public import Sharp.Recursion29Push
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Recursion
variable {d : ℕ}

open Loom (Row Table Slots atWord applyTo)
open scoped BigOperators
variable {ι α β : Type*} {f g : Row ι → ℝ}
open Matrix (vecMulVec)
open Flex (Mat)
open Hinge (Coefs diag block motion tangent deposit carry pushed)
open scoped Matrix
variable {O A B : Mat d} {k i j : Fin d} {x u : Space d}
    {F : Space d → ℝ} {w v : Coefs} {a θ : ℝ}
/-- One constant coordinate, the signed motion and two copies of
the conditional mean and covariance (value and first variation). -/
inductive Index (d : ℕ)
  | one
  | signal
  | pos (i : Fin d)
  | vel (i : Fin d)
  | cov (i j : Fin d)
  | rate (i j : Fin d)
  deriving DecidableEq, Fintype

abbrev State (d : ℕ) := Row (Index d)

def pack (r h : ℝ) (x y : Space d) (C B : Mat d) : State d
  | .one => r
  | .signal => h
  | .pos i => x i
  | .vel i => y i
  | .cov i j => C i j
  | .rate i j => B i j

def mean (X : State d) (i : Fin d) := X (.pos i)
def velocity (X : State d) (i : Fin d) := X (.vel i)
def cov (X : State d) : Mat d := Matrix.of fun i j => X (.cov i j)
def rate (X : State d) : Mat d := Matrix.of fun i j => X (.rate i j)

def beginAt (z : Space d) := pack 1 0 z 0 0 0

/-- Coefficient of θ for a step of length θ². -/
def first (k : Fin d) (a : ℝ) (w v : Coefs) (z u : Space d) (X : State d) : State d :=
  pack 0 ((u ⬝ᵥ z)*X .one)
    (P k w u *ᵥ mean X + X .one • kick w u a)
    (Pdot k w v u *ᵥ mean X + P k w u *ᵥ velocity X + X .one • kick v u a)
    (pair (P k w u) (cov X))
    (pair (Pdot k w v u) (cov X) + pair (P k w u) (rate X))

/-- Exact next coefficient, including powers of θ from transporting
both indices of the covariance. -/
def second (k : Fin d) (a : ℝ) (w v : Coefs) (θ : ℝ) (u : Space d) (X : State d) : State d :=
  pack 0 0
    (Q k w u *ᵥ mean X + X .one • bias k w a)
    (Qdot k w v u *ᵥ mean X + Q k w u *ᵥ velocity X + X .one • bias k v a)
    (pair (Q k w u) (cov X) + carry (delta k w u θ) (cov X) + X .one • source k w)
    (pair (Qdot k w v u) (cov X) + pair (Q k w u) (rate X) +
      pushed (delta k w u θ) (deltaDot k w v u θ) (cov X) (rate X) +
      X .one • source k v)

def update (k : Fin d) (a : ℝ) (w v : Coefs) (θ : ℝ) (z u : Space d) (X : State d) :=
  X + θ • first k a w v z u X + θ^2 • second k a w v θ u X

def advance (k : Fin d) (a : ℝ) (w v : Coefs) (θ : ℝ) (z u : Space d)
    (h : ℝ) (x y : Space d) (C B : Mat d) :=
  let M := motion k u w θ
  let D := tangent k u w v θ
  pack 1 (h+θ*(u ⬝ᵥ z))
    (M *ᵥ x + Hinge.shift k u w θ a)
    (D *ᵥ x + M *ᵥ y + Hinge.shift k u v θ a)
    (carry M C + deposit k w θ)
    (pushed M D C B + deposit k v θ)

theorem pack_add (r s h t : ℝ) (x y z u : Space d) (A B C D : Mat d) :
    pack r h x y A B + pack s t z u C D =
      pack (r+s) (h+t) (x+z) (y+u) (A+C) (B+D) := by
  funext i
  cases i <;> rfl

theorem pack_smul (a r h : ℝ) (x y : Space d) (A B : Mat d) :
    a • pack r h x y A B = pack (a*r) (a*h) (a • x) (a • y) (a • A) (a • B) := by
  funext i
  cases i <;> rfl

theorem update_pack (k : Fin d) (a : ℝ) (w v : Coefs) (θ : ℝ) (z u : Space d)
    (h : ℝ) (x y : Space d) (C B : Mat d) :
    update k a w v θ z u (pack 1 h x y C B) =
      advance k a w v θ z u h x y C B := by
  let X := pack 1 h x y C B
  have he : mean X = x := rfl
  have hf : velocity X = y := rfl
  have hg : cov X = C := rfl
  have hi : rate X = B := rfl
  have hj : X .one = 1 := rfl
  simp only [update,first,second,show pack 1 h x y C B = X from rfl,he,hf,hg,hi,hj,
    one_smul,mul_one,pack_smul,advance,motion_apply,tangent_apply,
    shift_split,move_cov,move_dotCov]
  unfold X
  rw [pack_add,pack_add]
  simp only [mul_zero,add_zero]
  congr 1 <;> module

#print axioms update_pack

end Recursion
end
end Landau.Sharp
