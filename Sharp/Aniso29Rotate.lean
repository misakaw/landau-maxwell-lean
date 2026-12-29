module
public import Sharp.Aniso29MovingHeat
public import Sharp.Turn28Commute
public import Sharp.Coupon28Cold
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

def rot2 (i j : Fin d) (f : Space d → ℝ) : Space d → ℝ := rot i j (rot i j f)

def coldTrace (k : Fin d) (f : Space d → ℝ) (x : Space d) :=
  beta d * ∑ i, ∑ j, Turn.missing k i j * rot2 i j f x

def coldRot (k : Fin d) (M : Space d) (f : Space d → ℝ) (x : Space d) :=
  beta d * ∑ i, ∑ j, Turn.missing k i j * (M i-M j) *
    D i (D j (rot i j f)) x

def coldDist (k : Fin d) (M : Space d) (i : Fin d) :=
  beta d * ∑ j, Turn.missing k i j * (M i-M j)

theorem cold_hessian_identity (k : Fin d) (M : Space d) (f : Space d → ℝ) (x : Space d) :
    beta d * ∑ i, ∑ j, Turn.missing k i j * (M i-M j) *
        (D i (D i f) x-D j (D j f) x) =
      2*heat (coldDist k M) f x := by
  let c : Fin d → Fin d → ℝ := fun i j => Turn.missing k i j*(M i-M j)
  have hanti (i j : Fin d) : c i j = -c j i := by
    dsimp [c]
    rw [Turn.missing_symm]
    ring
  have hswap : (∑ i, ∑ j, c i j * D j (D j f) x) =
      -(∑ i, (∑ j, c i j) * D i (D i f) x) := by
    calc
      _ = ∑ j, ∑ i, c i j * D j (D j f) x := by rw [Finset.sum_comm]
      _ = ∑ j, ∑ i, -(c j i * D j (D j f) x) := by
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro i hi
        rw [hanti]
        ring
      _ = ∑ j, -(∑ i, c j i * D j (D j f) x) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [← Finset.sum_neg_distrib]
      _ = -(∑ j, (∑ i, c j i) * D j (D j f) x) := by
        rw [Finset.sum_neg_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [← Finset.sum_mul]
      _ = _ := rfl
  have hsplit (i : Fin d) :
      (∑ j, c i j * (D i (D i f) x-D j (D j f) x)) =
        (∑ j, c i j) * D i (D i f) x - ∑ j, c i j * D j (D j f) x := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_mul]
  unfold heat coldDist
  calc
    _ = beta d * ((∑ i, (∑ j, c i j) * D i (D i f) x) -
        (∑ i, ∑ j, c i j * D j (D j f) x)) := by
      change beta d * ∑ i, ∑ j, c i j *
        (D i (D i f) x-D j (D j f) x) = _
      congr 1
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      exact hsplit i
    _ = beta d * (2 * (∑ i, (∑ j, c i j) * D i (D i f) x)) := by
      rw [hswap]
      ring
    _ = 2 * (beta d * (∑ i, (∑ j, c i j) * D i (D i f) x)) := by ring
    _ = 2 * (∑ i, beta d * ((∑ j, c i j) * D i (D i f) x)) := by
      rw [Finset.mul_sum]
    _ = 2 * (∑ i, (beta d * ∑ j, c i j) * D i (D i f) x) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by rfl

theorem cold_trace_algebra (k : Fin d) (M : Space d) (f : Space d → ℝ)
    (a b : ℝ) (x : Space d) :
    (∑ i, ∑ j, (a*(beta d*Turn.missing k i j)*rot2 i j f x +
      b*(beta d*Turn.missing k i j)*
        (4*(M i-M j)*D i (D j (rot i j f)) x +
          2*(M i-M j)*(D i (D i f) x-D j (D j f) x)))) =
      a*coldTrace k f x + 4*b*(coldRot k M f x + heat (coldDist k M) f x) := by
  have htrace : (∑ i, ∑ j, a*(beta d*Turn.missing k i j)*rot2 i j f x) =
      a*coldTrace k f x := by
    unfold coldTrace
    calc
      _ = ∑ i, ∑ j, (a*beta d)*(Turn.missing k i j*rot2 i j f x) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = a*(beta d*∑ i, ∑ j, Turn.missing k i j*rot2 i j f x) := by
        calc
          _ = ∑ i, (a*beta d)*∑ j, Turn.missing k i j*rot2 i j f x := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [← Finset.mul_sum]
          _ = (a*beta d)*∑ i, ∑ j, Turn.missing k i j*rot2 i j f x := by
            rw [← Finset.mul_sum]
          _ = _ := by ring
      _ = _ := by ring
  have hrot : (∑ i, ∑ j, b*(beta d*Turn.missing k i j)*
        (4*(M i-M j)*D i (D j (rot i j f)) x)) = 4*b*coldRot k M f x := by
    unfold coldRot
    calc
      _ = ∑ i, ∑ j, (4*b*beta d)*
          (Turn.missing k i j*(M i-M j)*D i (D j (rot i j f)) x) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = ∑ i, (4*b*beta d)*∑ j,
          Turn.missing k i j*(M i-M j)*D i (D j (rot i j f)) x := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.mul_sum]
      _ = (4*b*beta d)*∑ i, ∑ j,
          Turn.missing k i j*(M i-M j)*D i (D j (rot i j f)) x := by
        rw [← Finset.mul_sum]
      _ = _ := by ring
  have hhess : (∑ i, ∑ j, b*(beta d*Turn.missing k i j)*
        (2*(M i-M j)*(D i (D i f) x-D j (D j f) x))) =
      4*b*heat (coldDist k M) f x := by
    calc
      _ = ∑ i, ∑ j, (2*b*beta d)*
          (Turn.missing k i j*(M i-M j)*(D i (D i f) x-D j (D j f) x)) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = 2*b*(beta d*∑ i, ∑ j,
          Turn.missing k i j*(M i-M j)*(D i (D i f) x-D j (D j f) x)) := by
        calc
          _ = ∑ i, (2*b*beta d)*∑ j,
              Turn.missing k i j*(M i-M j)*(D i (D i f) x-D j (D j f) x) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [← Finset.mul_sum]
          _ = (2*b*beta d)*∑ i, ∑ j,
              Turn.missing k i j*(M i-M j)*(D i (D i f) x-D j (D j f) x) := by
            rw [← Finset.mul_sum]
          _ = _ := by ring
      _ = 4*b*heat (coldDist k M) f x := by
        rw [cold_hessian_identity]
        ring
  calc
    _ = (∑ i, ∑ j, a*(beta d*Turn.missing k i j)*rot2 i j f x) +
        (∑ i, ∑ j, b*(beta d*Turn.missing k i j)*
          (4*(M i-M j)*D i (D j (rot i j f)) x)) +
        (∑ i, ∑ j, b*(beta d*Turn.missing k i j)*
          (2*(M i-M j)*(D i (D i f) x-D j (D j f) x))) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      ring
    _ = _ := by rw [htrace,hrot,hhess]; ring

private theorem rot_hess_identity (i j : Fin d) (hf : ContDiff ℝ ∞ f)
    (x : Space d) :
    rot i j (D i (D j f)) x = D i (D j (rot i j f)) x +
      D i (D i f) x - D j (D j f) x := by
  by_cases hij : i = j
  · subst j
    have hz : rot i i f = 0 := by
      funext y
      simp [rot]
    have hz2 : rot i i (D i (D i f)) = 0 := by
      funext y
      simp [rot]
    rw [hz, hz2]
    have hzero : D i (D i (0 : Space d → ℝ)) x = 0 := by
      change D i (D i (fun _ : Space d => (0:ℝ))) x = 0
      have hi : D i (fun _ : Space d => (0:ℝ)) = fun _ => (0:ℝ) := by
        funext y
        exact D_const i y 0
      rw [hi, D_const]
    rw [hzero]
    simp
  ·
    have h2 := D_rot i j j x (smooth_D i hf)
    have hcomm := D_comm i j x hf
    have hcommRot := D_comm j i x (smooth_rot i j hf)
    have hAf : (fun y => D i (rot i j f) y) =
        fun y => rot i j (D i f) y + D j f y := by
      funext y
      simpa [hij] using D_rot i j i y hf
    have hB := congrArg (fun u : Space d → ℝ => D j u x) hAf
    rw [D_add j x (smooth_rot i j (smooth_D i hf)) (smooth_D j hf)] at hB
    rw [hcommRot] at hB
    have hC : D j (rot i j (D i f)) x =
        rot i j (D j (D i f)) x - D i (D i f) x := by
      have hji : j ≠ i := Ne.symm hij
      simpa [hij, hji] using h2
    have hcommFn : D j (D i f) = D i (D j f) := by
      funext y
      exact (D_comm i j y hf).symm
    rw [hC, hcommFn] at hB
    linarith

theorem rotate_squared_backward_gap (M : Space d) (i j : Fin d)
    (hf : ContDiff ℝ ∞ f) (x : Space d) :
    Velocity.backward M (rot2 i j f) x - rot2 i j (Velocity.backward M f) x =
      4*(M i-M j)*D i (D j (rot i j f)) x +
        2*(M i-M j)*(D i (D i f) x-D j (D j f) x) := by
  have h1 := rotate_gap M i j (smooth_rot i j hf) x
  have h0 := rotate_gap M i j hf
  have hlin : rot i j (fun y => 2*(M i-M j)*D i (D j f) y) x =
      2*(M i-M j)*rot i j (D i (D j f)) x := by
    rw [rot_const_mul i j x (2*(M i-M j)) (smooth_D i (smooth_D j hf))]
  calc
    _ = (Velocity.backward M (rot i j (rot i j f)) x -
          rot i j (Velocity.backward M (rot i j f)) x) +
        rot i j (fun y => Velocity.backward M (rot i j f) y -
          rot i j (Velocity.backward M f) y) x := by
      simp [rot2, rot_sub i j x (smooth_backward M (smooth_rot i j hf))
        (smooth_rot i j (smooth_backward M hf))]
    _ = 2*(M i-M j)*D i (D j (rot i j f)) x +
        2*(M i-M j)*rot i j (D i (D j f)) x := by
      rw [h1]
      have hh : (fun y => Velocity.backward M (rot i j f) y -
          rot i j (Velocity.backward M f) y) =
          fun y => 2*(M i-M j)*D i (D j f) y := by
        funext y
        exact h0 y
      rw [hh, hlin]
    _ = _ := by rw [rot_hess_identity i j hf x]; ring

theorem rotate_squared_quad_of_equal (q : Space d) (i j : Fin d)
    (hij : q i = q j) (x : Space d) : rot2 i j (quad q) x = 0 := by
  have hrotq : rot i j (quad q) = 0 := by
    funext y
    change y i * D j (quad q) y - y j * D i (quad q) y = 0
    rw [quad_D, quad_D]
    change y i * (q j*y j) - y j*(q i*y i) = 0
    rw [hij]
    ring
  unfold rot2
  rw [hrotq]
  have hz : rot i j (fun _ : Space d => (0:ℝ)) = 0 := by
    funext y
    change y i * D j (fun _ : Space d => (0:ℝ)) y -
      y j * D i (fun _ : Space d => (0:ℝ)) y = 0
    rw [D_const j y 0, D_const i y 0]
    ring
  exact congrFun hz x

theorem rotate_squared_change (M q : Space d) (i j : Fin d)
    {F : ℝ → Space d → ℝ}
    (hj : Jet S t F (fun x => -Velocity.backward M (F t) x + quad q x)) :
    Change M S t (fun s x => rot2 i j (F s) x)
      (fun x => rot2 i j (quad q) x +
        4*(M i-M j)*D i (D j (rot i j (F t))) x +
        2*(M i-M j)*(D i (D i (F t)) x-D j (D j (F t)) x)) := by
  obtain ⟨N,hF⟩ := hj.poly t
  let f : Space d → ℝ := F t
  have hf : Poly N f := by simpa [f] using hF
  have hjet := (hj.spin i j).spin i j
  refine ⟨_,hjet,fun x => ?_⟩
  have hsource : rot2 i j (fun y => -Velocity.backward M f y + quad q y) x =
      rot2 i j (quad q) x - rot2 i j (Velocity.backward M f) x := by
    have hbase : (fun y => -Velocity.backward M f y + quad q y) =
        fun y => quad q y - Velocity.backward M f y := by
      funext y
      ring
    rw [hbase]
    have hin : rot i j (fun y => quad q y - Velocity.backward M f y) =
        fun y => rot i j (quad q) y - rot i j (Velocity.backward M f) y := by
      funext y
      exact rot_sub i j y (quad_poly q).smooth (hF.backward M).smooth
    unfold rot2
    rw [hin]
    exact rot_sub i j x (smooth_rot i j (quad_poly q).smooth)
      (smooth_rot i j (hF.backward M).smooth)
  have hgap := rotate_squared_backward_gap M i j hf.smooth x
  have hjderiv : (rot2 i j (fun y => -Velocity.backward M f y + quad q y)) x =
      rot2 i j (quad q) x - rot2 i j (Velocity.backward M f) x := hsource
  change (rot2 i j (fun y => -Velocity.backward M f y + quad q y)) x +
      Velocity.backward M (rot2 i j f) x = _
  rw [hjderiv]
  unfold rot2 at hgap ⊢
  linarith

theorem rotate_squared_change_of_equal (M q : Space d) (i j : Fin d)
    (hij : q i = q j) {F : ℝ → Space d → ℝ}
    (hj : Jet S t F (fun x => -Velocity.backward M (F t) x + quad q x)) :
    Change M S t (fun s x => rot2 i j (F s) x)
      (fun x => 4*(M i-M j)*D i (D j (rot i j (F t))) x +
        2*(M i-M j)*(D i (D i (F t)) x-D j (D j (F t)) x)) := by
  have h := rotate_squared_change M q i j hj
  obtain ⟨u,hu,he⟩ := h
  refine ⟨u,hu,fun x => ?_⟩
  have hquad := rotate_squared_quad_of_equal q i j hij x
  simpa [hquad] using he x

theorem rotate_squared_scaled_change (M q : Space d) (i j : Fin d)
    {X : ℝ → ℝ} {Xdot : ℝ}
    (hX : HasDerivWithinAt X Xdot S t) {F : ℝ → Space d → ℝ}
    (hj : Jet S t F (fun x => -Velocity.backward M (F t) x + quad q x)) :
    Change M S t (fun s x => X s * rot2 i j (F s) x)
      (fun x => Xdot * rot2 i j (F t) x + X t *
        (rot2 i j (quad q) x +
          4*(M i-M j)*D i (D j (rot i j (F t))) x +
          2*(M i-M j)*(D i (D i (F t)) x-D j (D j (F t)) x))) := by
  simpa using (rotate_squared_change M q i j hj).scale hX

theorem rotate_squared_scaled_change_of_equal (M q : Space d) (i j : Fin d)
    (hij : q i = q j) {X : ℝ → ℝ} {Xdot : ℝ}
    (hX : HasDerivWithinAt X Xdot S t) {F : ℝ → Space d → ℝ}
    (hj : Jet S t F (fun x => -Velocity.backward M (F t) x + quad q x)) :
    Change M S t (fun s x => X s * rot2 i j (F s) x)
      (fun x => Xdot * rot2 i j (F t) x + X t *
        (4*(M i-M j)*D i (D j (rot i j (F t))) x +
          2*(M i-M j)*(D i (D i (F t)) x-D j (D j (F t)) x))) := by
  simpa using (rotate_squared_change_of_equal M q i j hij hj).scale hX

theorem cold_trace_scaled_change (k : Fin d) (M q : Space d)
    {X : ℝ → ℝ} {Xdot : ℝ}
    (hX : HasDerivWithinAt X Xdot S t)
    (hq : ∀ i j, Turn.missing k i j ≠ 0 → q i = q j)
    {F : ℝ → Space d → ℝ}
    (hj : Jet S t F (fun x => -Velocity.backward M (F t) x + quad q x)) :
    Change M S t (fun s x => X s * coldTrace k (F s) x)
      (fun x => Xdot * coldTrace k (F t) x +
        4*X t*(coldRot k M (F t) x + heat (coldDist k M) (F t) x)) := by
  have hpair (i j : Fin d) :
      Change M S t
        (fun s x => (X s * (beta d * Turn.missing k i j))*rot2 i j (F s) x)
        (fun x => Xdot*(beta d*Turn.missing k i j)*rot2 i j (F t) x +
          X t*(beta d*Turn.missing k i j)*
            (rot2 i j (quad q) x +
              4*(M i-M j)*D i (D j (rot i j (F t))) x +
              2*(M i-M j)*(D i (D i (F t)) x-D j (D j (F t)) x))) := by
    have hbase := rotate_squared_change M q i j hj
    have hcoeff : HasDerivWithinAt
        (fun s => X s * (beta d * Turn.missing k i j))
        (Xdot * (beta d * Turn.missing k i j)) S t := hX.mul_const _
    by_cases hzero : Turn.missing k i j = 0
    · simpa [hzero] using (hbase.scale hcoeff)
    · have heq := hq i j hzero
      simpa [rotate_squared_quad_of_equal q i j heq] using
        (rotate_squared_change_of_equal M q i j heq hj).scale hcoeff
  have hinner (i : Fin d) := Change.sum (M:=M) (S:=S) (t:=t)
    (fun j => hpair i j)
  have hsum := Change.sum (M:=M) (S:=S) (t:=t) hinner
  obtain ⟨p,hp,he⟩ := hsum
  have hpath : (fun s x => ∑ i, ∑ j,
      (X s*(beta d*Turn.missing k i j))*rot2 i j (F s) x) =
      (fun s x => X s*coldTrace k (F s) x) := by
    funext s x
    calc
      _ = ∑ i, ∑ j, (X s*beta d)*(Turn.missing k i j*rot2 i j (F s) x) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = X s * (beta d * ∑ i, ∑ j,
          Turn.missing k i j*rot2 i j (F s) x) := by
        calc
          _ = ∑ i, (X s*beta d) * ∑ j,
              Turn.missing k i j*rot2 i j (F s) x := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [← Finset.mul_sum]
          _ = (X s*beta d) * ∑ i, ∑ j,
              Turn.missing k i j*rot2 i j (F s) x := by rw [← Finset.mul_sum]
          _ = _ := by ring
      _ = X s*coldTrace k (F s) x := by rfl
  have hpath_t : (fun y => X t*coldTrace k (F t) y) =
      (fun y => ∑ i, ∑ j,
        (X t*(beta d*Turn.missing k i j))*rot2 i j (F t) y) :=
    (congrFun hpath t).symm
  refine ⟨p,?_,fun x => ?_⟩
  · simpa [hpath] using hp
  have hquad (i j : Fin d) :
      X t * (beta d * Turn.missing k i j) * rot2 i j (quad q) x = 0 := by
    by_cases hm : Turn.missing k i j = 0
    · simp [hm]
    · have heq := hq i j hm
      rw [rotate_squared_quad_of_equal q i j heq x]
      ring
  have he' := he x
  rw [hpath] at he'
  have he'' := he'
  simp_rw [mul_add] at he''
  simp_rw [hquad] at he''
  have hfinal : p x + Velocity.backward M
      (fun y => ∑ i, ∑ j, (X t*(beta d*Turn.missing k i j))*rot2 i j (F t) y) x =
      Xdot*coldTrace k (F t) x +
        4*X t*(coldRot k M (F t) x + heat (coldDist k M) (F t) x) := by
    rw [show (fun y => ∑ i, ∑ j,
        (X t*(beta d*Turn.missing k i j))*rot2 i j (F t) y) =
        fun y => X t*coldTrace k (F t) y by
          funext y
          calc
            _ = ∑ i, ∑ j, (X t*beta d)*(Turn.missing k i j*rot2 i j (F t) y) := by
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              intro j hj
              ring
            _ = X t * (beta d * ∑ i, ∑ j,
                Turn.missing k i j*rot2 i j (F t) y) := by
              calc
                _ = ∑ i, (X t*beta d) * ∑ j,
                    Turn.missing k i j*rot2 i j (F t) y := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  rw [← Finset.mul_sum]
                _ = (X t*beta d) * ∑ i, ∑ j,
                    Turn.missing k i j*rot2 i j (F t) y := by rw [← Finset.mul_sum]
                _ = _ := by ring
            _ = X t*coldTrace k (F t) y := by rfl]
    rw [he'']
    simp only [zero_add]
    calc
      _ = ∑ i, ∑ j, (Xdot*(beta d*Turn.missing k i j)*rot2 i j (F t) x +
          X t*(beta d*Turn.missing k i j)*
            (4*(M i-M j)*D i (D j (rot i j (F t))) x +
              2*(M i-M j)*(D i (D i (F t)) x-D j (D j (F t)) x))) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := cold_trace_algebra k M (F t) Xdot (X t) x
  change p x + Velocity.backward M (fun y => X t*coldTrace k (F t) y) x =
    Xdot*coldTrace k (F t) x +
      4*X t*(coldRot k M (F t) x + heat (coldDist k M) (F t) x)
  rw [hpath_t]
  exact hfinal

theorem coldTrace_eq_part_defect (hd : 2 ≤ d) (k : Fin d) (M : Space d)
    (f : Space d → ℝ) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    coldTrace k f x = 2*(Velocity.backward M f x - part (star k) M f x) := by
  simpa [coldTrace, rot2, beta] using (Turn.defect hd k M hf x (1:ℝ)).symm

end Delta
end Dual
end
end Landau.Sharp
