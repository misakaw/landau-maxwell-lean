module
public import Sharp.Lift29HotPass
public import Sharp.Lift29HotScale
public import Sharp.ShiftPolar28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat
namespace Hot
open Turn
variable {d n m : ℕ} {x z M p : Space d} {f g : Scalar d} {i j k : Fin d}
  {ν : Curve d} {μ : Measure (Space d)} {t s a b T r P l c v u : ℝ}

variable {M' : ℝ → Space d} {W V : ℝ → Form d} {F : ℝ → Scalar d}

theorem Equation.centered (h : Equation W M' ν k (fun _ => z) 0 T) (ht : t ∈ Icc 0 T) :
    W t (fun _ => 1) = 0 := by
  let f : Scalar d := fun _ => 1
  have hf := Poly.const (d:=d) 0 1
  have hz (M : Space d) : Velocity.backward M f = 0 := by
    funext x
    have hx (a : Channel d) : X a f = 0 := funext (X_const a 1)
    have hy (a : Channel d) : X a (0 : Scalar d) x = 0 := X_const a 0 x
    simp only [Velocity.backward,laplace,hx,hy,mul_zero,Finset.sum_const_zero]
    simp [Velocity.euler,f,D_const]
  have hu : twist k z f = 0 := by
    funext x
    simp [twist,f,rot,D_const]
  have he := stationary (g:=fun s => W s f) ht.1
    ((h.cont hf).mono (Icc_subset_Icc le_rfl ht.2)) (by
      intro s hs
      obtain ⟨V,hv,hr⟩ := h.evolution s ⟨hs.1,hs.2.le.trans ht.2⟩
      have hd := hv (f:=f) hf
      rw [hr (f:=f) hf,hz,hu] at hd
      simpa using hd)
  rw [h.start,LinearMap.zero_apply] at he
  exact he

def arm (k : Fin d) (x : Space d) := ((1/2 : ℝ) • Shift.off k x)

def transverse (k : Fin d) (x : Space d) := r2 (Shift.off k x)/order d

theorem arm_zero (k : Fin d) (x : Space d) : arm k x k = 0 := by
  simp [arm,Shift.off_axis]

theorem arm_dot (k : Fin d) (x : Space d) :
    (∑ i, arm k x i*x i) = r2 (Shift.off k x)/2 := by
  have he (i : Fin d) : arm k x i*x i = (Shift.off k x i)^2/2 := by
    by_cases hi : i = k
    · simp [hi,Shift.off_axis,arm_zero]
    simp [arm,Shift.off,e,Ne.symm hi]
    ring
  simp only [he,r2,Finset.sum_div]

theorem arm_norm (k : Fin d) (x : Space d) :
    (∑ i, (arm k x i)^2) = r2 (Shift.off k x)/4 := by
  change r2 (arm k x) = _
  rw [arm,r2_smul]
  ring

theorem twist_coordinate (k : Fin d) (x y : Space d) :
    twist k (arm k x) (fun v => v k) y = ∑ i, arm k x i*y i := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = k
  · simp [hi,arm_zero]
  simp [rot,D_coord,hi]

#print axioms Equation.centered
#print axioms arm_dot

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
