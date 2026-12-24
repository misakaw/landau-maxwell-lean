module

public import Landau.RootSecond
public import Landau.PlaneSlice

@[expose] public section

/-! The actual unweighted quantities in (12), with the normalization
used in the manuscript. The only spectral statement used below is (13). -/

namespace Landau.Velocity
open MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

variable {d : ℕ} (i j : Fin d) (g : Space d → ℝ)

def planeDelta := 4 * normSq (D i g) - 4 * normSq (D j g)
def planeB := 4 * (normSq (D i (rot i j g)) + normSq (D j (rot i j g)))
def planeM := 4 * normSq (fun x => D i (D i g) x + D j (D j g) x)
def planeG := 4 * (normSq (rot i j (rot i j g)) - normSq (rot i j g))

def FourierBound : Prop :=
  0 ≤ planeG i j g ∧ |planeDelta i j g| ≤ planeB i j g/2 +
    Real.sqrt (planeM i j g * planeG i j g/6)

structure FourierDomain : Prop where
  smooth : ContDiff ℝ ∞ g
  l2 : MemLp g 2 volume
  grad : ∀ k, MemLp (D k g) 2 volume
  hess : ∀ k l, MemLp (D k (D l g)) 2 volume
  spin : MemLp (rot i j g) 2 volume
  mixed : ∀ k, MemLp (D k (rot i j g)) 2 volume
  twice : MemLp (rot i j (rot i j g)) 2 volume

namespace Regular
variable {u : Space d → ℝ} [IsProbabilityMeasure (law u)]
  (h : Regular u)
include h

theorem root_domain : FourierDomain i j (root u) :=
  ⟨smooth_root h.smooth,mem_root h.smooth,mem_D_root h,h.mem_DD_root,
    mem_rot_root h i j,h.mem_Drot_root i j,h.mem_rotrot_root i j⟩

theorem delta_eq : planeDelta i j (root u) = (h.planarMoments i j).delta := by
  unfold planeDelta normSq
  rw [energy_D_root h.smooth,energy_D_root h.smooth]
  simp only [Plane.Moments.delta,planarMoments,Plane.Fields.moments,fields,← bracket_inner]
  rfl

theorem planeG_eq : planeG i j (root u) = (h.planarMoments i j).angularGap := by
  have hs : 4 * normSq (rot i j (rot i j (root u))) =
      energy u (rot i j (rot i j u)) - energy u (fun x => (rot i j u x)^2)/12 :=
    (Direction.spin i j).square_norm h.smooth (h.spin i j) (h.second i j i j)
  have h₁ : 4 * normSq (rot i j (root u)) = energy u (rot i j u) := energy_rot_root h.smooth i j
  unfold planeG
  rw [mul_sub,hs,h₁]
  simp only [Plane.Moments.angularGap,planarMoments,Plane.Fields.moments,fields,
    ← bracket_inner,energy]
  ring

theorem planeB_eq : planeB i j (root u) = (h.planarMoments i j).mixedGrad := by
  unfold planeB
  rw [mul_add,h.mixed_norm,h.mixed_norm]
  simp only [Plane.Moments.mixedGrad,planarMoments,Plane.Fields.moments,fields,
    ← bracket_inner,energy]
  ring

theorem planeM_eq : planeM i j (root u) = (h.planarMoments i j).lap := by
  let b := fun k => augment (D k (D k u)) (fun x => (D k u x)^2)
  have he (k : Fin d) (x : Space d) :
      2 * D k (D k (root u)) x = root u x * b k x :=
    (Direction.shift k).root_square h.smooth x
  have hm (k : Fin d) : MemLp (b k) 2 (law u) := augment_mem (h.hess k k) (h.p_sq k)
  have hs (k : Fin d) : energy u (b k) =
      energy u (D k (D k u)) - energy u (fun x => (D k u x)^2)/12 :=
    (four_energy h.smooth (he k)).symm.trans
      ((Direction.shift k).square_norm h.smooth (h.score k) (h.hess k k))
  have h₁ : planeM i j (root u) = energy u (fun x => b i x + b j x) := by
    apply four_energy h.smooth (g := fun x => D i (D i (root u)) x + D j (D j (root u)) x)
    intro x
    rw [mul_add,he,he,mul_add]
  rw [h₁,energy_add (hm i) (hm j), hs i, hs j]
  unfold b
  rw [h.hessian_cross]
  simp only [Plane.Moments.lap,Plane.Moments.pure1,Plane.Moments.pure2,
    Plane.Moments.cross,planarMoments,Plane.Fields.moments,fields,← bracket_inner,energy]

theorem spectral_of_root (hf : FourierBound i j (root u)) :
    (h.planarMoments i j).Spectral := by
  unfold FourierBound at hf
  rwa [h.planeG_eq,h.delta_eq,h.planeB_eq,h.planeM_eq] at hf

end Regular
end
end Landau.Velocity
