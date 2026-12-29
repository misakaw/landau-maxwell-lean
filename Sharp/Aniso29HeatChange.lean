module
public import Sharp.Aniso29Axis
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {d : ℕ} {n : ℕ} {S : Set ℝ} {t : ℝ}

namespace Delta

theorem anisotropic_axis_change (hd : 2 ≤ d) (M q : Space d) (k : Fin d)
    {F : ℝ → Space d → ℝ} (hj : Jet S t F
      (fun x => -Velocity.backward M (F t) x + quad q x)) :
    Change M S t (fun s x => hess k k (F s) x)
      (fun x => q k - 2*beta d *
        (∑ j ∈ Finset.univ.erase k, hess j j (F t) x) -
        4*beta d*rotDiv k (F t) x) := by
  obtain ⟨N,hF⟩ := hj.poly t
  let f : Space d → ℝ := F t
  have hf : Poly N f := by simpa [f] using hF
  have hJet : Jet S t (fun s x => hess k k (F s) x)
      (hess k k (fun x => -Velocity.backward M f x + quad q x)) := by
    simpa [hess,f] using (hj.dx k).dx k
  refine ⟨_,hJet,fun x => ?_⟩
  have hcomm := twice hd M k hf.smooth x
  have hrot := rot_hess_div_identity hd k hf x
  have hlap : lap f x = hess k k f x +
      ∑ j ∈ Finset.univ.erase k, hess j j f x := by
    unfold lap hess
    rw [← Finset.sum_erase_add Finset.univ (fun j => D j (D j f) x) (Finset.mem_univ k)]
    ring
  have hderiv : hess k k (fun z => -Velocity.backward M f z + quad q z) x =
      q k - hess k k (Velocity.backward M f) x := by
    have hfun : (fun z => -Velocity.backward M f z + quad q z) =
        fun z => quad q z - Velocity.backward M f z := by funext z; ring
    have hinner : ∀ z, D k (fun y => quad q y - Velocity.backward M f y) z =
        D k (quad q) z - D k (Velocity.backward M f) z := by
      intro z
      exact D_sub k z (quad_poly q).smooth (hF.backward M).smooth
    change D k (D k (fun z => -Velocity.backward M f z + quad q z)) x = _
    rw [hfun]
    rw [show D k (fun z => quad q z - Velocity.backward M f z) =
        fun z => D k (quad q) z - D k (Velocity.backward M f) z by funext z; exact hinner z]
    rw [D_sub k x ((quad_poly q).dx k).smooth ((hF.backward M).dx k).smooth]
    simp [quad_D, linear_D, f, hess]
  calc
    _ = q k + (Velocity.backward M (hess k k f) x -
        hess k k (Velocity.backward M f) x) := by rw [hderiv]; ring
    _ = q k + (4*hess k k f x - 2*beta d *
        (2*mixed k f x + lap f x - hess k k f x)) := by
      change q k + (Velocity.backward M (D k (D k f)) x -
        D k (D k (Velocity.backward M f)) x) = _
      rw [hcomm]
      rfl
    _ = q k - 2*beta d *
        (∑ j ∈ Finset.univ.erase k, hess j j f x) -
        4*beta d*rotDiv k f x := by
      rw [hrot, hlap]
      have ho : (d:ℝ)-1 = order d := by unfold order; ring
      rw [ho]
      unfold beta
      field_simp [(order_pos hd).ne']
      ring

end Delta
end Dual
end
end Landau.Sharp
