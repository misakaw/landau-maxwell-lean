module
public import Sharp.FieldFrame
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
open Landau.Angular
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ}
variable {u : Space d → ℝ} (x : Space d)

private theorem col_dot (i : Fin d) (v : Space d) : dot (e i) v = v i := by
  simp [dot,e]

private theorem wedge_diff (v w a b : Space d) :
    half (fun i j => (wedge v w i j - wedge a b i j)^2) =
      dot v v * dot w w - dot v w * dot w v +
      (dot a a * dot b b - dot a b * dot b a) -
      2 * (dot v a * dot w b - dot v b * dot w a) := by
  rw [← contract_wedge,← contract_wedge,← contract_wedge]
  unfold contract
  rw [← half_mul,← half_add,← half_sub]
  exact half_congr fun i j => by ring

private theorem comm_row (F : Arr d) (hf : ∀ i j, F j i = -F i j) (i j : Fin d) :
    half (fun k l => (ident d j k * F i l - ident d j l * F i k +
      (ident d i k * F l j - ident d i l * F k j))^2) =
        dot (F i) (F i) + dot (F j) (F j) - 2*(F i j)^2 -
          2 * (if j = i then dot (F i) (F i) else 0) := by
  have he (k l : Fin d) :
      ident d j k * F i l - ident d j l * F i k +
      (ident d i k * F l j - ident d i l * F k j) =
      wedge (e j) (F i) k l - wedge (e i) (F j) k l := by
    rw [hf j l,hf j k]
    unfold wedge e ident
    ring
  have h0 (k : Fin d) : F k k = 0 := by linarith only [hf k k]
  simp only [he]
  rw [wedge_diff, dot_comm (F i) (e j), dot_comm (F j) (e i),dot_comm (F i) (e i)]
  simp only [col_dot,h0,e,hf i j]
  by_cases hij : j = i
  · subst j
    simp [h0]
  simp [hij,Ne.symm hij]
  ring

private theorem comm_total (F : Arr d) (hf : ∀ i j, F j i = -F i j) :
    half (fun i j => half (fun k l =>
      (ident d j k * F i l - ident d j l * F i k +
        (ident d i k * F l j - ident d i l * F k j))^2)) =
      2 * ((d:ℝ)-2) * half (fun i j => (F i j)^2) := by
  simp_rw [comm_row F hf]
  rw [half_sub,half_sub,half_add,half_mul,half_mul,
    half_swap (fun i _ => dot (F i) (F i))]
  simp only [half,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,← Finset.mul_sum,dot,pow_two]
  ring

theorem double_rotation_norm (hu : ContDiff ℝ ∞ u) :
    half (fun i j => half (fun k l =>
      (rot i j (rot k l u) x - rot k l (rot i j u) x)^2)) =
      2 * ((d:ℝ)-2) * Rotation.V u x := by
  simp_rw [fun i j k l => commutator i j k l x hu]
  exact comm_total (fun i j => rot i j u x) (fun i j => by rw [rot_flip i j])

theorem reversed_rotations (hu : ContDiff ℝ ∞ u) :
    half (fun k l => half (fun i j =>
      rot i j (rot k l u) x * rot k l (rot i j u) x)) =
      Rotation.N u x - ((d:ℝ)-2) * Rotation.V u x := by
  have h := double_rotation_norm x hu
  simp_rw [sub_sq] at h
  simp only [mul_assoc,half_add,half_sub,half_mul] at h
  rw [half_comm (fun i j k l => (rot i j (rot k l u) x)^2),
    half_comm (fun i j k l => rot i j (rot k l u) x * rot k l (rot i j u) x)] at h
  unfold Rotation.N
  linarith only [h]

#print axioms double_rotation_norm
#print axioms reversed_rotations
end
end Landau.Sharp
