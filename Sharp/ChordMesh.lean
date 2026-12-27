module
public import Sharp.ChordAverages
public import Sharp.ChordBessel
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

theorem full_mesh (t : ℝ) (n : ℕ) : ((n+1:ℕ):ℝ) * mesh t n = t := by
  have he : mesh t n = t*mesh 1 n := by simp [mesh]
  rw [he,mul_left_comm,mesh_exact,mul_one]

theorem mesh_gain (hd : 2 ≤ d) (ht : 0 < t) (n : ℕ) :
    gain d (mesh t n) ^ (n+1) ≤ Real.exp (gainRate d*t) :=
  growth_pow (gainRate_nonneg hd) (mesh_pos ht n).le (full_mesh t n).le

theorem integrated_limit {c f : ℝ → ℝ} {L : ℝ} (ht : 0 < t)
    (hL : 0 < L) (hc : Continuous c) (hz : f 0 = 0)
    (hf : ∀ s, HasDerivAt f (2*c s-L*f s) s) :
    Tendsto (fun n => integrated L c (mesh t n) (n+1)) refineNat (𝓝 (f t)) := by
  have hh (x : ℝ) : HasDerivAt (fun u => f (t*u))
      (2*t*c (t*x) - L*t*f (t*x)) x := by
    apply ((hf (t*x)).comp x ((hasDerivAt_id' x).const_mul t)).congr_deriv
    ring
  have he (n k : ℕ) : integrated L c (mesh t n) (k+1) =
      clockEuler (L*t) (4*t^2) (fun x => 2*t*c (t*x)) (mesh 1 n)
        (integrated L c (mesh t n) k) k := by
    rw [integrated_succ,clockEuler,show mesh t n = t*mesh 1 n by simp [mesh],
      mul_left_comm (k:ℝ) t]
    ring
  have hl := clockEuler_limit (F := fun n => integrated L c (mesh t n))
    (f := fun x => f (t*x)) (g := fun x => 2*t*c (t*x)) (mul_pos hL ht)
    (by fun_prop) hh (fun _ => by simp [integrated,hz]) he
  simpa only [mul_one] using hl

theorem loss_limit (hd : 2 ≤ d) (ht : 0 < t) (K : ℝ) :
    Tendsto (fun n => loss d (mesh t n) K (n+1)) refineNat (𝓝 0) := by
  let C := t*((8*count d*K)^2*Real.exp (gainRate d*t)^2)
  have hl : Tendsto (fun n => C * Real.sqrt (mesh t n)) refineNat (𝓝 0) := by
    simpa using (mesh_limit t).sqrt.const_mul C
  apply squeeze_zero' _ _ hl
  · refine Eventually.of_forall fun n => ?_
    have := mesh_pos ht n
    unfold loss
    positivity
  refine Eventually.of_forall fun n => ?_
  have hg := mesh_gain hd ht n
  have hh := mesh_pos ht n
  have hx := pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans (gain_ge hd hh.le)) _) hg 2
  have hc := mul_le_mul_of_nonneg_left hx (sq_nonneg (8*count d*K))
  unfold loss C
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [mul_right_comm,full_mesh,mul_pow (8*count d*K)]
  exact mul_le_mul_of_nonneg_left hc ht.le

#print axioms integrated_limit
#print axioms loss_limit

end Chord

end
end Landau.Sharp
