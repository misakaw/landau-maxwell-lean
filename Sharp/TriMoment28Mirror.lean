module
public import Sharp.TriMoment28Word
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Rotation
open scoped Matrix

/-- The generators are the interchange of the two transverse coordinates
and the reflection of the first transverse coordinate. -/
def mirror (b : Bool) : TriGauss.Mat :=
  if b then !![1,0,0;0,0,1;0,1,0] else !![1,0,0;0,-1,0;0,0,1]

def letterMap (b : Bool) (a : Choice) : Choice :=
  if b then (!a.1,a.2) else (a.1,if a.1 then !a.2 else a.2)

def reword (b : Bool) {N : ℕ} (σ : Pattern N) : Pattern N := fun i => letterMap b (σ i)

theorem reword_involutive (b : Bool) (N : ℕ) :
    Function.Involutive (reword (N:=N) b) := by
  intro σ
  funext i
  change letterMap b (letterMap b (σ i)) = _
  generalize σ i = a
  rcases a with ⟨u,v⟩
  cases b <;> cases u <;> cases v <;> rfl

theorem average_reword (b : Bool) {N : ℕ} (f : Pattern N → ℝ) :
    uniform (fun σ => f (reword b σ)) = uniform f := by
  unfold uniform
  congr 1
  let e : Pattern N ≃ Pattern N := (reword_involutive b N).toPerm
  exact Fintype.sum_equiv e _ _ fun _ => rfl

@[simp] theorem mirror_transpose (b : Bool) : (mirror b)ᵀ = mirror b := by
  ext i j
  cases b <;> fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem mirror_sq (b : Bool) : mirror b * mirror b = 1 := by
  ext i j
  cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [mirror,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

theorem mirror_source (b : Bool) : mirror b * source = source * mirror b := by
  ext i j
  cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [source,mirror,Matrix.mul_apply,Fin.sum_univ_succ]

theorem mirror_damp (b : Bool) (a : Choice) (h : ℝ) :
    mirror b * applyLetter a h = applyLetter (letterMap b a) h * mirror b := by
  rcases a with ⟨u,v⟩
  rw [applyLetter,damp,Matrix.mul_smul,applyLetter,damp,Matrix.smul_mul]
  ext i j
  cases b <;> cases u <;> cases v <;> fin_cases i <;> fin_cases j <;>
    norm_num [mirror,letterMap,signSine,turn,Matrix.mul_apply,Fin.sum_univ_succ]

theorem mirror_damp_t (b : Bool) (a : Choice) (h : ℝ) :
    mirror b * (applyLetter a h)ᵀ = (applyLetter (letterMap b a) h)ᵀ * mirror b := by
  have he := congrArg Matrix.transpose (mirror_damp b (letterMap b a) h)
  have hd : letterMap b (letterMap b a) = a := by
    rcases a with ⟨u,v⟩
    cases b <;> cases u <;> cases v <;> rfl
  simpa only [hd,Matrix.transpose_mul,mirror_transpose] using he.symm

end Rotation

#print axioms Rotation.average_reword
#print axioms Rotation.mirror_damp

end
end Landau.Sharp.TriMoment
