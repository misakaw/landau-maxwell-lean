module
public import Sharp.Digits28UniODE
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

inductive Mode | column | covariance
  deriving DecidableEq

abbrev Vars := ℕ → ℝ

def mono (w : Vars) : List ℕ → ℝ
  | [] => 1
  | j::L => w j * mono w L

def variation (w v : Vars) : List ℕ → ℝ
  | [] => 0
  | j::L => v j * mono w L + w j * variation w v L

/-- Four times the physical drift, including the clock derivative. -/
def action (m : Mode) (q : ℝ) (w : Vars) : Vars
  | 0 => if m = .column then (-8*w 0) else (-20*w 0 - 20*q*w 6 + 96*q^12 - 104*q^13)
  | 1 => if m = .column then (-6*w 1) else (-18*w 1 - 18*q*w 7)
  | 2 => if m = .column then (-6*w 2) else (-18*w 2 - 18*q*w 8)
  | 3 => if m = .column then (-8*w 3 - 8*q*w 0) else (-12*w 3 - 12*q*w 9 + 4*w 0 + 4*q*w 6 - 48*q^12 + 52*q^13)
  | 4 => if m = .column then (-6*w 4 - 6*q*w 1) else (-12*w 4 - 12*q*w 10)
  | 5 => if m = .column then (-6*w 5 - 6*q*w 2) else (0)
  | 6 => -20*w 6 - 8*q^12
  | 7 => -18*w 7
  | 8 => -18*w 8
  | 9 => -12*w 9 + 4*w 6 + 4*q^12
  | 10 => -12*w 10
  | _ => 0

/-- Twice the diffusion coefficient for one of the two hot–cold planes. -/
def noise (m : Mode) (j : Bool) (q : ℝ) (w : Vars) : Vars
  | 0 => if m = .column then (if j then -2*w 1 else -2*w 2) else (if j then -4*w 1 - 2*q*w 7 else -4*w 2 - 2*q*w 8)
  | 1 => if m = .column then (if j then 2*w 0 else 0) else (if j then -2*w 3 - q*w 9 + 2*w 0 + q*w 6 else -2*w 4 - q*w 10)
  | 2 => if m = .column then (if j then 0 else 2*w 0) else (if j then -2*w 4 - q*w 10 else 4*w 0 + 2*w 3 + 2*q*w 6 + q*w 9)
  | 3 => if m = .column then (if j then -2*w 4 - q*w 1 else -2*w 5 - q*w 2) else (if j then 4*w 1 + 2*q*w 7 else 0)
  | 4 => if m = .column then (if j then 2*w 3 + q*w 0 else 0) else (if j then 2*w 2 + q*w 8 else 2*w 1 + q*w 7)
  | 5 => if m = .column then (if j then 0 else 2*w 3 + q*w 0) else (if j then 0 else 0)
  | 6 => if j then -4*w 7 else -4*w 8
  | 7 => if j then -2*w 9 + 2*w 6 else -2*w 10
  | 8 => if j then -2*w 10 else 4*w 6 + 2*w 9
  | 9 => if j then 4*w 7 else 0
  | 10 => if j then 2*w 8 else 2*w 7
  | _ => 0

/-- Four times the physical generator, before averaging over the state. -/
def generator (m : Mode) (q : ℝ) (w : Vars) : List ℕ → ℝ
  | [] => 0
  | j::L => action m q w j * mono w L + w j * generator m q w L +
      noise m true q w j * variation w (noise m true q w) L +
      noise m false q w j * variation w (noise m false q w) L

def features {ι : Type} (I : ι → List ℕ) (w : Vars) (k : ι) := mono w (I k)

def startState (seed : ℕ) : Vars := fun j => if j = seed then 1 else 0

theorem mono_seed (seed : ℕ) (L : List ℕ) :
    mono (startState seed) L = ((if L.all (· == seed) then 1 else 0 : ℤ) : ℝ) := by
  induction L with
  | nil => simp [mono]
  | cons j L ih =>
    by_cases h : j = seed
    · simp [mono,ih,startState,h]
    · simp [mono,ih,startState,h]

/-- The clock step is half a physical time step to first order. -/
structure Model (ι : Type) where
  mode : Mode
  indices : ι → List ℕ
  seed : ℕ
  table : Table ι
  length : ∀ i, (indices i).length ≤ 4
  range : ∀ i j, j ∈ indices i → j < 11
  initial : ∀ i, table.sol 1 i = features indices (startState seed) i
  ode : ∀ q i, table.slope q i = table.system q (table.sol q) i
  closes : ∀ q w i, generator mode q w (indices i) / 2 = table.system q (features indices w) i

end
end Landau.Sharp.TriMoment
