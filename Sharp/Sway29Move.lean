module
public import Sharp.Sway29Change
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Sway
open Flex AngleMix
variable {d : ℕ}
variable {n : ℕ} {w : Fin n → ℝ}

section

variable {C P : ℝ → Fin n → (Mat d)} {Y V H D : ℝ → Fin n → Space d}
variable {M : Space d} {r u : ℝ}

def comoving (M : Space d) (u r : ℝ) : Space d :=
  fun i => Real.exp ((u-r)*M i)

theorem comoving_positive (M : Space d) (u r : ℝ) (i : Fin d) : 0 < comoving M u r i :=
  Real.exp_pos _

theorem comoving_deriv (M : Space d) (u r : ℝ) (i : Fin d) :
    HasDerivAt (fun z => comoving M u z i) (-M i * comoving M u r i) r := by
  have h := (((hasDerivAt_id' r).const_sub u).mul_const (M i)).exp
  rw [show -M i * comoving M u r i = Real.exp ((u-r)*M i) * (-1*M i) by
    unfold comoving;ring]
  exact h

def movingVec (M : Space d) (u : ℝ) (F : ℝ → Fin n → Space d) (r : ℝ) (i : Fin n) :=
  changeVec (comoving M u r) (F r i)

def movingCov (M : Space d) (u : ℝ) (F : ℝ → Fin n → (Mat d)) (r : ℝ) (i : Fin n) :=
  changeCov (comoving M u r) (F r i)

@[simp] theorem movingVec_base (M : Space d) (u : ℝ) (F : ℝ → Fin n → Space d) :
    movingVec M u F u = F u := by
  funext i j
  simp [movingVec,change_coord,comoving]

@[simp] theorem movingCov_base (M : Space d) (u : ℝ) (F : ℝ → Fin n → (Mat d)) :
    movingCov M u F u = F u := by
  funext i
  ext j k
  simp [movingCov,change_entry,comoving]

theorem movingVec_deriv (i : Fin n) (u : ℝ)
    (hy : HasPointDerivAt (fun z => Y z i) (boostVec M (Y r i) (V r i)) r) :
    HasPointDerivAt (fun z => movingVec M u Y z i)
      (boostVec 0 (movingVec M u Y r i) (movingVec M u V r i)) r := by
  intro j
  simp only [boostVec, Pi.zero_apply,zero_mul,add_zero,movingVec,change_coord]
  convert (comoving_deriv M u r j).mul (hy j) using 1
  dsimp only [boostVec]
  ring

theorem movingCov_deriv (i : Fin n) (u : ℝ)
    (hc : HasMatDerivAt (fun z => C z i) (boostMat M (C r i) (P r i)) r) :
    HasMatDerivAt (fun z => movingCov M u C z i)
      (boostMat 0 (movingCov M u C r i) (movingCov M u P r i)) r := by
  intro j k
  simp only [boostMat, Matrix.of_apply,Pi.zero_apply,zero_mul,add_zero,movingCov,change_entry]
  convert ((comoving_deriv M u r j).mul (hc j k)).mul (comoving_deriv M u r k) using 1
  dsimp only [boostMat, Matrix.of_apply,Pi.mul_apply]
  ring

#print axioms movingCov_deriv
#print axioms movingVec_deriv
end

section

variable {C P : ℝ → Fin n → (Mat d)} {Y V H D : ℝ → Fin n → Space d}
variable {M : Space d} {r u : ℝ}

theorem FrameAt.move (h : FrameAt w M C P Y V H D r) (u : ℝ) :
    FrameAt w 0 (movingCov M u C) (movingCov M u P) (movingVec M u Y)
      (movingVec M u V) (movingVec M u H) (movingVec M u D) r := by
  refine ⟨h.proper.change (comoving_positive M u r), fun i => change_symm (h.symm i) _,
    fun i => movingCov_deriv i u (h.cov i),fun i => movingVec_deriv i u (h.mean i),
    fun i => movingVec_deriv i u (h.test i),?_,?_,?_⟩
  · intro i j k
    simp only [movingCov,change_entry]
    exact (((comoving_deriv M u r j).continuousAt).mul (h.dcov i j k)).mul
      (comoving_deriv M u r k).continuousAt
  · intro i j
    simp only [movingVec,change_coord]
    exact ((comoving_deriv M u r j).continuousAt).mul (h.dmean i j)
  · intro i j
    simp only [movingVec,change_coord]
    exact ((comoving_deriv M u r j).continuousAt).mul (h.dtest i j)

def RestDerivative :=
  ∀ {n : ℕ} {w : Fin n → ℝ} {C P : ℝ → Fin n → (Mat d)}
    {Y V H D : ℝ → Fin n → Space d} {u : ℝ},
    (∀ᶠ r in 𝓝 u, FrameAt w 0 C P Y V H D r) →
    HasDerivAt (fun z => action w (C z) (Y z) (H z))
      (action w (C u) (Y u) (D u) + feedback w (C u) (Y u) (H u) (V u) (P u)) u

#print axioms FrameAt.move
end

section

variable {C P : ℝ → Fin n → (Mat d)} {Y V H D : ℝ → Fin n → Space d}
variable {M : Space d} {r u : ℝ}

/-- The moving diagonal frame can be removed at every point by an actual
change of variables with its Jacobian. This also transforms the derivatives
of all the input paths in a neighborhood, as required by the integral rule. -/
theorem differential_of_rest (hd : RestDerivative (d := d)) : Differential (d := d) := by
  intro n w M C P Y V H D u h
  have hr := hd (h.mono fun _ hr => hr.move u)
  simp only [movingCov_base,movingVec_base] at hr
  apply hr.congr_of_eventuallyEq
  filter_upwards [h] with r h'
  exact (h'.proper.change_action (comoving_positive M u r) (Y r) (H r)).symm

theorem rest_iff : RestDerivative (d := d) ↔ Differential (d := d) :=
  ⟨differential_of_rest,fun h _ _ _ _ _ _ _ _ _ hf => h hf⟩

#print axioms differential_of_rest
#print axioms rest_iff
end

end Sway
end
end Landau.Sharp
