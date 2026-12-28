module
public import Sharp.Pivot28Total
public import Sharp.Response28Series
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Prompt.Pivot
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}
variable {A B : ℝ}

private theorem bh_time_deriv (t : ℝ) :
    HasDerivAt (fun s => bh (Axial.timeX s))
      (bc (Axial.timeX t) - 4*bh (Axial.timeX t)) t := by
  have hx := Axial.timeX_deriv t
  have hy : HasDerivAt (fun s => y (Axial.timeX s)) (-y (Axial.timeX t)) t := by
    simpa [y, Axial.r] using hx.const_sub 1
  have h := ((hy.pow 2).sub (hy.pow 5)).div_const 3
  apply h.congr_deriv
  unfold bh bc
  ring

private theorem bc_time_deriv (t : ℝ) :
    HasDerivAt (fun s => bc (Axial.timeX s))
      (2*bh (Axial.timeX t) - 3*bc (Axial.timeX t)) t := by
  have hx := Axial.timeX_deriv t
  have hy : HasDerivAt (fun s => y (Axial.timeX s)) (-y (Axial.timeX t)) t := by
    simpa [y, Axial.r] using hx.const_sub 1
  have h := ((hy.pow 2).const_mul 2 |>.add (hy.pow 5)).div_const 3
  apply h.congr_deriv
  unfold bh bc
  ring

private theorem addH_time_deriv (δ κ t : ℝ) :
    HasDerivAt (fun s => addH (Axial.timeX s) δ κ)
      (-4*addH (Axial.timeX t) δ κ + addC (Axial.timeX t) δ κ +
        2*κ*δ*y (Axial.timeX t) *
          (bc (Axial.timeX t)-4*bh (Axial.timeX t))) t := by
  let x := Axial.timeX t
  let p := fun s : ℝ => bc (Axial.timeX s)-4*bh (Axial.timeX s)
  let q := fun s : ℝ => 2*bh (Axial.timeX s)-3*bc (Axial.timeX s)
  have hx := Axial.timeX_deriv t
  have hp : HasDerivAt p (q t-4*p t) t := by
    dsimp [p,q]
    have h1 := bc_time_deriv t
    have h2 := bh_time_deriv t
    convert h1.sub (h2.const_mul 4) using 1
  have hbh := bh_time_deriv t
  have hp' := (hx.mul hp)
  have hsum := (hbh.const_mul (2*κ^2*δ)).add (hp'.const_mul (2*κ*δ))
  convert hsum using 1
  · ext s
    simp [p, addH]
    ring
  · simp [p, q, addH, addC, bh, bc, y, Axial.r]
    ring

private theorem addC_time_deriv (δ κ t : ℝ) :
    HasDerivAt (fun s => addC (Axial.timeX s) δ κ / 2)
      (addH (Axial.timeX t) δ κ - 3/2*addC (Axial.timeX t) δ κ +
        κ*δ*y (Axial.timeX t) *
          (2*bh (Axial.timeX t)-3*bc (Axial.timeX t))) t := by
  let x := Axial.timeX t
  let p := fun s : ℝ => bc (Axial.timeX s)-4*bh (Axial.timeX s)
  let q := fun s : ℝ => 2*bh (Axial.timeX s)-3*bc (Axial.timeX s)
  have hx := Axial.timeX_deriv t
  have hq : HasDerivAt q (2*p t-3*q t) t := by
    dsimp [p,q]
    have h1 := bh_time_deriv t
    have h2 := bc_time_deriv t
    convert (h1.const_mul 2).sub (h2.const_mul 3) using 1
  have hbc := bc_time_deriv t
  have hq' := (hx.mul hq)
  have hsum := (hbc.const_mul (κ^2*δ)).add (hq'.const_mul (κ*δ))
  convert hsum using 1
  · ext s
    simp [q, addC]
    ring
  · simp [p, q, addH, addC, bh, bc, y, Axial.r]
    ring

private theorem avg_off (hn : Standard μ₀) (k : Fin 3) (δ : ℝ)
    (hδ : diffusivity μ₀ k = δ) :
    avg (fun m : Fin 3 => if m = k then 0 else Velocity.diagonal μ₀ m) = 2*δ/3 := by
  obtain ⟨i,j,hi,hj,hij⟩ := Early.pair k
  have htrace : Velocity.diagonal μ₀ k + Velocity.diagonal μ₀ i +
      Velocity.diagonal μ₀ j = 3 := by
    have h := hn.trace
    rw [Early.triple hi hj hij] at h
    exact h
  have hhot : Velocity.diagonal μ₀ k = 3-2*δ := by
    dsimp [diffusivity] at hδ
    norm_num [order] at hδ
    linarith
  have hsum : Velocity.diagonal μ₀ i+Velocity.diagonal μ₀ j = 2*δ := by
    linarith
  unfold avg
  rw [Early.triple hi hj hij]
  simp [hi, hj]
  rw [hsum]

private theorem Jpool_hot (hn : Standard μ₀) (k : Fin 3) (δ t : ℝ)
    (hδ : diffusivity μ₀ k = δ) : Ray.Jpool μ₀ k t k = 2*δ*bh (Axial.timeX t) := by
  have havg := avg_off hn k δ hδ
  have hfast : fast 3 = 5 := by norm_num [fast, order]
  have hE2 := unit_power t 2
  have hE5 := unit_power t 5
  norm_num only [Nat.cast_ofNat] at hE2 hE5
  rw [Ray.Jpool_axis, havg, hfast]
  rw [← hE2, ← hE5]
  unfold bh
  ring

private theorem Jpool_cold_sum (hn : Standard μ₀) (k i j : Fin 3)
    (hi : i ≠ k) (hj : j ≠ k) (hij : i ≠ j) (δ t : ℝ)
    (hδ : diffusivity μ₀ k = δ) :
    Ray.Jpool μ₀ k t i + Ray.Jpool μ₀ k t j = 2*δ*bc (Axial.timeX t) := by
  have havg := avg_off hn k δ hδ
  have hfast : fast 3 = 5 := by norm_num [fast, order]
  have hE2 := unit_power t 2
  have hE5 := unit_power t 5
  norm_num only [Nat.cast_ofNat] at hE2 hE5
  have hsum : Velocity.diagonal μ₀ i + Velocity.diagonal μ₀ j = 2*δ := by
    have htrace := hn.trace
    rw [Early.triple hi hj hij] at htrace
    have hδ' : Velocity.diagonal μ₀ k = 3-2*δ := by
      dsimp [diffusivity] at hδ
      norm_num [order] at hδ
      linarith
    norm_num at htrace
    linarith
  rw [Ray.Jpool_transverse μ₀ k i hi t, Ray.Jpool_transverse μ₀ k j hj t,
    havg, hfast]
  rw [← hE2, ← hE5]
  have h2 := congrArg (fun v : ℝ => y (Axial.timeX t)^2*v) hsum
  have h5 := congrArg (fun v : ℝ => y (Axial.timeX t)^5*v) hsum
  unfold bc
  nlinarith

private theorem force_hot (w : Space 3) (k i j : Fin 3)
    (hi : i ≠ k) (hj : j ≠ k) (hij : i ≠ j) (hwi : w i = w j) (c : ℝ) :
    force (star k) w c k = c*(w i-2*w k) := by
  have hr : row (star k) w k = w i+w j := by
    unfold row
    rw [Early.triple hi hj hij]
    simp [star, off, hi, hj, hi.symm, hj.symm]
  have hd : drift (star k) k = 2 := by
    rw [axis_drift Early.h3 k]
    simp [axis]
  have ho : order 3 = 2 := by norm_num [order]
  unfold force
  rw [hr, hd, hwi]
  rw [ho]
  ring_nf

private theorem force_cold (w : Space 3) (k i j : Fin 3)
    (hi : i ≠ k) (hj : j ≠ k) (hij : i ≠ j) (_hwi : w i = w j) (c : ℝ) :
    force (star k) w c i = c*(w k/2-3/2*w i) := by
  have hr : row (star k) w i = w k := by
    unfold row
    rw [Early.triple hi hj hij]
    simp [star, off, hi, hj]
  have hd : drift (star k) i = 3/2 := by
    rw [axis_drift Early.h3 k]
    have ho : order 3 = 2 := by norm_num [order]
    have hn : Axial.n (order 3) = 3/2 := by rw [ho]; norm_num [Axial.n]
    simp [axis, hi, hn]
  have ho : order 3 = 2 := by norm_num [order]
  unfold force
  rw [hr, hd]
  rw [ho]
  ring_nf

private theorem correction_rate_eq (hn : Standard μ₀) (k : Fin 3)
    (δ κ A B T t : ℝ) (hδ : diffusivity μ₀ k = δ) :
    (∑ m, evolve (axis k A B) T t m *
        (axis k (2*κ*δ*y (Axial.timeX t)*(bc (Axial.timeX t)-4*bh (Axial.timeX t)))
          (κ*δ*y (Axial.timeX t)*(2*bh (Axial.timeX t)-3*bc (Axial.timeX t))) m)) =
      2*κ*(∑ m, force (star k) (evolve (axis k A B) T t)
        (y (Axial.timeX t)) m * Ray.Jpool μ₀ k t m) := by
  obtain ⟨i,j,hi,hj,hij⟩ := Early.pair k
  let w := evolve (axis k A B) T t
  have hwi : w i = w j := by
    dsimp [w]
    exact Prompt.evolve_eq hi hj A B T t
  have hwi' : evolve (axis k A B) T t i = evolve (axis k A B) T t j := by
    simpa [w] using hwi
  have hfh := force_hot w k i j hi hj hij hwi (y (Axial.timeX t))
  have hfc := force_cold w k i j hi hj hij hwi (y (Axial.timeX t))
  have hqeq : force (star k) w (y (Axial.timeX t)) i =
      force (star k) w (y (Axial.timeX t)) j := by
    rw [hfc, force_cold w k j i hj hi hij.symm (hwi.symm) (y (Axial.timeX t)), hwi]
  have hJh := Jpool_hot hn k δ t hδ
  have hJc := Jpool_cold_sum hn k i j hi hj hij δ t hδ
  have hfh' : force (star k) (evolve (axis k A B) T t) (y (Axial.timeX t)) k =
      y (Axial.timeX t) * (evolve (axis k A B) T t i -
        2*evolve (axis k A B) T t k) := by simpa [w] using hfh
  have hfc' : force (star k) (evolve (axis k A B) T t) (y (Axial.timeX t)) i =
      y (Axial.timeX t) * (evolve (axis k A B) T t k / 2 -
        3/2*evolve (axis k A B) T t i) := by simpa [w] using hfc
  have hqeq' : force (star k) (evolve (axis k A B) T t) (y (Axial.timeX t)) i =
      force (star k) (evolve (axis k A B) T t) (y (Axial.timeX t)) j := by
    simpa [w] using hqeq
  rw [Early.triple hi hj hij, Early.triple hi hj hij]
  simp [axis, hi, hj]
  rw [← hqeq', hfh', hfc', hJh]
  have hcoll : y (Axial.timeX t) *
      (evolve (axis k A B) T t k / 2 - 3/2*evolve (axis k A B) T t i) *
        Ray.Jpool μ₀ k t i +
      y (Axial.timeX t) *
      (evolve (axis k A B) T t k / 2 - 3/2*evolve (axis k A B) T t i) *
        Ray.Jpool μ₀ k t j =
      y (Axial.timeX t) *
        (evolve (axis k A B) T t k / 2 - 3/2*evolve (axis k A B) T t i) *
          (2*δ*bc (Axial.timeX t)) := by
    rw [← mul_add, hJc]
  have hcollfull :
      (y (Axial.timeX t) *
          (evolve (axis k A B) T t i - 2*evolve (axis k A B) T t k) *
          (2*δ*bh (Axial.timeX t))) +
        y (Axial.timeX t) *
          (evolve (axis k A B) T t k / 2 - 3/2*evolve (axis k A B) T t i) *
            Ray.Jpool μ₀ k t i +
        y (Axial.timeX t) *
          (evolve (axis k A B) T t k / 2 - 3/2*evolve (axis k A B) T t i) *
            Ray.Jpool μ₀ k t j =
      y (Axial.timeX t) *
          (evolve (axis k A B) T t i - 2*evolve (axis k A B) T t k) *
          (2*δ*bh (Axial.timeX t)) +
        y (Axial.timeX t) *
          (evolve (axis k A B) T t k / 2 - 3/2*evolve (axis k A B) T t i) *
            (2*δ*bc (Axial.timeX t)) := by
    rw [add_assoc, hcoll]
  rw [hcollfull]
  rw [← hwi']
  ring

theorem due (hn : Standard μ₀) (ha : 0 < A) (hb : 0 < B)
    (hk : ∀ i, Velocity.diagonal μ₀ i ≤ Velocity.diagonal μ₀ k)
    (hz : Zone (Axial.timeX T) (diffusivity μ₀ k))
    (hx : Axial.timeX T ≤ 1/39) (hd : diffusivity μ₀ k ≤ 1/200)
    (ht : t ∈ Ioc 0 T) (hc : TaxBound μ₀ k t) :
    ∃ r, HasDerivAt (bill k (diffusivity μ₀ k) κ A B T) r t ∧
      (gauge (diffusivity μ₀ k) κ).due
        (Clock.basic.scheme μ₀ k (axis k A B) T) μ₀ k (axis k A B) T t ≤ r := by
  let δ := diffusivity μ₀ k
  let p := axis k A B
  let S := Clock.basic.scheme μ₀ k p T
  let add : ℝ → Space 3 := fun s =>
    axis k (addH (Axial.timeX s) δ κ) (addC (Axial.timeX s) δ κ / 2)
  let addRate : ℝ → Space 3 := fun s =>
    axis k (2*κ*δ*y (Axial.timeX s)*(bc (Axial.timeX s)-4*bh (Axial.timeX s)))
      (κ*δ*y (Axial.timeX s)*(2*bh (Axial.timeX s)-3*bc (Axial.timeX s)))
  have hF : ∀ m, HasDerivAt (fun s => add s m)
      (loss (add t) m + addRate t m) t := by
    intro m
    by_cases hm : m = k
    · subst m
      simp only [add, addRate, axis, ite_true]
      have h := addH_time_deriv δ κ t
      apply HasDerivAt.congr_deriv h
      rw [axis_loss Early.h3 k (addH (Axial.timeX t) δ κ)
        (addC (Axial.timeX t) δ κ/2)]
      simp [axis]
      ring
    · simp only [add, addRate, axis, ite_eq_right hm]
      have h := addC_time_deriv δ κ t
      apply HasDerivAt.congr_deriv h
      rw [axis_loss Early.h3 k (addH (Axial.timeX t) δ κ)
        (addC (Axial.timeX t) δ κ/2)]
      simp [axis, hm, order, Axial.n]
      ring
  have hcorr := evolve_pair Early.h3 p T t hF
  have htotal := total_deriv k δ A B T t
  have hbill : HasDerivAt (bill k δ κ A B T)
      (totalRate k δ A B T t +
        ∑ m, evolve p T t m * addRate t m) t := by
    unfold bill
    have hcorr' : HasDerivAt (fun s => ∑ i, evolve p T s i * add s i)
        (∑ i, evolve p T t i * addRate t i) t := by
      apply hcorr.congr_deriv
      apply Finset.sum_congr rfl
      intro i hi
      ring
    exact htotal.add hcorr'
  have hrate :
      ∑ m, evolve p T t m * addRate t m =
        2*κ*(∑ m, (S.q t m) * Ray.Jpool μ₀ k t m) := by
    have hq : S.q t = force (star k) (evolve p T t) (y (Axial.timeX t)) := by
      funext m
      simp [S, Clock.basic, Clock.scheme, track, Scheme.q, p, y, Axial.r]
    rw [hq]
    exact correction_rate_eq hn k δ κ A B T t (by rfl)
  have hbase : (gauge δ 0).due S μ₀ k p T t ≤ totalRate k δ A B T t := by
    have hg0 : gauge δ 0 = baseGauge δ := by rfl
    simpa [hg0, δ, S, p] using base_due hn ha hb hk hz hx hd ht hc
  have hdue : (gauge δ κ).due S μ₀ k p T t =
      (gauge δ 0).due S μ₀ k p T t +
        2*κ*(∑ m, S.q t m * Ray.Jpool μ₀ k t m) := by
    simp [Delta.Gauge.due, Delta.Gauge.cost, Delta.Gauge.N, gauge]
  refine ⟨_, hbill, ?_⟩
  rw [hdue, hrate]
  linarith

theorem bill_cont (k : Fin 3) (δ κ A B T : ℝ) :
    Continuous (bill k δ κ A B T) := by
  have htotal : Continuous (total k δ A B T) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (total_deriv k δ A B T t).continuousAt
  have he : ∀ i, Continuous (fun t => evolve (axis k A B) T t i) := by
    intro i
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (evolve_deriv Early.h3 (axis k A B) T t i).continuousAt
  have ha : ∀ i, Continuous (fun t =>
      axis k (addH (Axial.timeX t) δ κ) (addC (Axial.timeX t) δ κ/2) i) := by
    have htime : Continuous Axial.timeX := by
      unfold Axial.timeX
      fun_prop
    have hhot : Continuous (fun t => addH (Axial.timeX t) δ κ) := by
      have h : Continuous (fun x => addH x δ κ) := by
        unfold addH bh bc y
        fun_prop
      exact h.comp htime
    have hcold : Continuous (fun t => addC (Axial.timeX t) δ κ/2) := by
      have h : Continuous (fun x => addC x δ κ/2) := by
        unfold addC bh bc y
        fun_prop
      exact h.comp htime
    intro i
    by_cases hi : i = k
    · simpa [axis, hi] using hhot
    · simpa [axis, hi] using hcold
  unfold bill
  exact htotal.add (continuous_finsetSum _ fun i _ => (he i).mul (ha i))

#print axioms due
#print axioms bill_cont

end Prompt.Pivot
end Dual
end
end Landau.Sharp
