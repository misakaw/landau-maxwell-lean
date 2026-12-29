module
public import Sharp.Drift28Move
public import Sharp.Poly28Change
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {d : ℕ} {n : ℕ} {S : Set ℝ} {t : ℝ} {f : Space d → ℝ}

namespace Delta

def beta (d : ℕ) : ℝ := 1 / order d
def hess (i j : Fin d) (f : Space d → ℝ) : Space d → ℝ := D i (D j f)
def rotGrad (k j : Fin d) (f : Space d → ℝ) : Space d → ℝ :=
  rot k j (D k f)
def rotDiv (k : Fin d) (f : Space d → ℝ) (x : Space d) : ℝ :=
  ∑ j ∈ Finset.univ.erase k, D j (rotGrad k j f) x

theorem rot_hess_div_identity (hd : 2 ≤ d) (k : Fin d) (hf : Poly n f) (x : Space d) :
    mixed k f x = rotDiv k f x + ((d:ℝ)-1)*hess k k f x := by
  let H : ℝ := hess k k f x
  have hpoint (j : Fin d) :
      rot k j (D j (D k f)) x =
        if j = k then 0 else D j (rotGrad k j f) x + H := by
    by_cases hj : j = k
    · subst j
      simp [rot]
    · have h := D_rot k j j x (smooth_D k hf.smooth)
      simp [hj] at h
      have h' : rot k j (D j (D k f)) x =
          D j (rot k j (D k f)) x + H := by
        dsimp [H,hess,rotGrad]
        linear_combination -h
      simpa [hj, rotGrad] using h'
  have hsum :
      (∑ j, rot k j (D j (D k f)) x) =
        rotDiv k f x + ((d:ℝ)-1)*H := by
    calc
      _ = ∑ j, (if j = k then 0 else D j (rotGrad k j f) x + H) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hpoint j
      _ = (∑ j ∈ Finset.univ.erase k, D j (rotGrad k j f) x) +
            ((Finset.univ.erase k).card:ℝ)*H := by
        let a : Fin d → ℝ := fun j => D j (rotGrad k j f) x
        have herase : Finset.univ.erase k = Finset.univ.filter (fun j : Fin d => j ≠ k) := by
          ext j
          simp
        have hsumA : (∑ j, if j = k then 0 else a j) = ∑ j ∈ Finset.univ.erase k, a j := by
          rw [herase, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro j hj
          by_cases hjk : j = k <;> simp [hjk]
        have hsumH : (∑ j, if j = k then 0 else H) =
            ((Finset.univ.erase k).card:ℝ)*H := by
          calc
            _ = ∑ j, (H - (if j = k then H else 0)) := by
              apply Finset.sum_congr rfl
              intro j hj
              by_cases hjk : j = k <;> simp [hjk]
            _ = (∑ _j : Fin d, H) - H := by
              rw [Finset.sum_sub_distrib]
              simp
            _ = ((Finset.univ.erase k).card:ℝ)*H := by
              have hcard : (Finset.univ.erase k).card = d-1 := by
                simp [Finset.card_erase_of_mem]
              rw [hcard]
              rw [Nat.cast_sub (by omega)]
              simp [Fintype.card_fin]
              ring
        calc
          _ = (∑ j, if j = k then 0 else a j) +
                (∑ j, if j = k then 0 else H) := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro j hj
              by_cases hjk : j = k <;> simp [a, hjk]
          _ = _ := by rw [hsumA, hsumH]
      _ = rotDiv k f x + ((d:ℝ)-1)*H := by
        rw [show ((Finset.univ.erase k).card:ℝ) = (d:ℝ)-1 by
          have hcard : (Finset.univ.erase k).card = d-1 := by
            simp [Finset.card_erase_of_mem]
          rw [hcard, Nat.cast_sub (by omega)]
          norm_num]
        rfl
  simpa [mixed,wave,H,hess] using hsum

end Delta
end Dual
end
end Landau.Sharp
