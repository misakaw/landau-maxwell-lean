module
public import Sharp.TriMoment28Model
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

abbrev Coord := Fin 11
abbrev State := Coord → ℝ

def ix (i : ℕ) : Coord := Fin.ofNat 11 i
def lift (w : State) : Vars := fun i => w (ix i)
def initial (n : ℕ) : State := fun i => startState n i.val

theorem ix_val (i : Coord) : ix i.val = i := by
  exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem initial_eq (n : ℕ) (l : List ℕ) (h : ∀ i ∈ l, i < 11) :
    mono (lift (initial n)) l = mono (startState n) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have he : (ix i).val = i := Nat.mod_eq_of_lt (h i (by simp))
    rw [mono,mono,ih (fun j hj => h j (List.mem_cons_of_mem i hj))]
    change startState n (ix i).val * _ = _
    rw [he]

def factor (h : ℝ) := (2-h)*(1+(1-h)^2)
def sine (h : ℝ) := Real.sqrt (h*factor h)

theorem sine_sq (hh : h ∈ Icc (0:ℝ) 1) : sine h ^ 2 = h*factor h := by
  have : 0 ≤ 2-h := by linarith only [hh.2]
  exact Real.sq_sqrt (mul_nonneg hh.1 (mul_nonneg this (by positivity)))

/-- The exact branch value is base + h·drift + e·noise with e²=h·factor h. -/
structure Jet where
  base : ℝ
  drift : ℝ
  noise : ℝ

def Jet.eval (h e : ℝ) (J : Jet) := J.base+h*J.drift+e*J.noise

def Jet.mul (h : ℝ) (U V : Jet) : Jet :=
  ⟨U.base*V.base,
    U.drift*V.base+U.base*V.drift+h*U.drift*V.drift+(factor h)*U.noise*V.noise,
    (U.base+h*U.drift)*V.noise+U.noise*(V.base+h*V.drift)⟩

def Jet.scale (k : ℝ) (U : Jet) : Jet := ⟨k*U.base,k*U.drift,k*U.noise⟩

theorem Jet.mul_eval (e : ℝ) (he : e^2 = h*factor h) (U V : Jet) :
    (U.mul h V).eval h e = U.eval h e*V.eval h e := by
  unfold eval mul
  dsimp only
  linarith only [congrArg (fun t => t*U.noise*V.noise) he]

theorem Jet.mul_scale (h k l : ℝ) (U V : Jet) :
    (U.scale k).mul h (V.scale l) = (U.mul h V).scale (k*l) := by
  unfold scale mul
  congr 1 <;> ring

def monomial (h : ℝ) (Z : Coord → Jet) : List ℕ → Jet
  | [] => ⟨1,0,0⟩
  | i::is => (Z (ix i)).mul h (monomial h Z is)

theorem mono_base (Z : Coord → Jet) (h : ℝ) (I : List ℕ) :
    (monomial h Z I).base = mono (fun i => (Z (ix i)).base) I := by
  induction I with
  | nil => rfl
  | cons i I ih => simp only [monomial,Jet.mul,ih,mono]

theorem mono_eval (Z : Coord → Jet) {e : ℝ} (he : e^2 = h*factor h) (I : List ℕ) :
    (monomial h Z I).eval h e = mono (fun i => (Z (ix i)).eval h e) I := by
  induction I with
  | nil => simp [monomial,mono,Jet.eval]
  | cons i I ih => rw [monomial,Jet.mul_eval e he,ih,mono]

theorem mono_average (Z : Coord → Jet) {e : ℝ} (he : e^2 = h*factor h) (I : List ℕ) :
    (mono (fun i => (Z (ix i)).eval h e) I+mono (fun i => (Z (ix i)).eval h (-e)) I)/2 =
      mono (fun i => (Z (ix i)).base) I + h*(monomial h Z I).drift := by
  rw [← mono_eval Z he,← mono_eval Z (show (-e)^2=h*factor h by rw [neg_sq,he]),← mono_base Z h]
  unfold Jet.eval
  ring

theorem mono_scale (Z : Coord → Jet) (h k : ℝ) (I : List ℕ) :
    monomial h (fun i => (Z i).scale k) I = (monomial h Z I).scale (k^I.length) := by
  induction I with
  | nil => simp [monomial,Jet.scale]
  | cons i I ih =>
    rw [monomial,ih,Jet.mul_scale,List.length_cons,pow_succ',monomial]

#print axioms mono_average
#print axioms mono_scale

end
end Landau.Sharp.TriMoment
