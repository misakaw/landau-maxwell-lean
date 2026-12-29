module
public import Sharp.SplitHeat29CoolRate
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Cool
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreCool
open Band (mix Flat mix_le mix_one)

namespace Tray
variable {p : Tray} {g a : ℝ}

theorem fraction {h M N l n : ℝ} (hn : 0 < n) (hh : 0 < h) (hM : 0 < M)
    (hN : 0 < N) (hl : 0 < l) (r H i X Y Q T U u Z : ℝ)
    (hval : 0 ≤ 2*n*u^6*h*M*N*l*Z-U^2*(M*N*l*(n*r*H^2+h*(n*Q+T))+
      h*(i*N*X^2+M*Y^2)*n)) :
    U^2*(r*H^2/h+(Q+T/n)+i*(X^2/(M*l))+Y^2/(N*l)) ≤ 2*u^6*Z := by
  field_simp
  linarith only [hval]

namespace Good
variable (hp : p.Good)
include hp

theorem corner (hg : g ∈ Icc (1/6:ℝ) (13/60)) (ha : a ∈ Icc (2:ℝ) 3)
    (ht : 0 ≤ Digits.Vector.CoreCool.value p.x p.y p.j p.w g a) :
    p.Enough g a := by
  obtain ⟨hh,hM,hN⟩ := hp.denom hg
  exact fraction hp.n0 hh hM hN (hp.prices ha).2 (p.r a) (p.H g) (p.j*(1-p.j))
    (p.first g a) (p.second g a) (p.plain g a) (p.taxNum a) p.U p.u _ ht

theorem representation (hg : g ∈ Icc (1/6:ℝ) (13/60)) (ha : a ∈ Icc (2:ℝ) 3) :
    p.total g a = (p.r a*p.H g)^2/(p.r a*p.h g) +
      p.small g a + p.j*(1-p.j)*(p.first g a^2/(p.M g*p.l a)) +
        p.second g a^2/(p.N g*p.l a) := by
  have hr := (hp.prices ha).1
  have hh := (hp.denom hg).1
  have : p.r a*p.H g^2/p.h g = (p.r a*p.H g)^2/(p.r a*p.h g) := by
    field_simp
  unfold total
  rw [this]
end Good
end Tray

namespace Tray

structure Along (p : Tray) (f k : ℝ → ℝ) : Prop where
  rH : Flat fun z => p.r (k z)*p.H (f z)
  rh : Flat fun z => p.r (k z)*p.h (f z)
  L : Flat fun z => p.small (f z) (k z)
  c : Flat fun z => p.first (f z) (k z)
  M : Flat fun z => p.M (f z)*p.l (k z)
  b : Flat fun z => p.second (f z) (k z)
  N : Flat fun z => p.N (f z)*p.l (k z)

namespace Along
variable {p : Tray} {f k : ℝ → ℝ} {x y z : ℝ}

theorem sweep (e : Along p f k) (hp : p.Good) (hxy : x < y)
    (hx : p.Enough (f x) (k x)) (hy : p.Enough (f y) (k y))
    (hf : ∀ z ∈ Icc x y, f z ∈ Icc (1/6:ℝ) (13/60))
    (hk : ∀ z ∈ Icc x y, k z ∈ Icc (2:ℝ) 3)
    (hz : z ∈ Icc x y) : p.Enough (f z) (k z) := by
  obtain ⟨t,ht,rfl⟩ := Band.split hz hxy
  have cx := left_mem_Icc.mpr hxy.le
  have cy := right_mem_Icc.mpr hxy.le
  obtain ⟨rx,lx⟩ := hp.prices (hk x cx)
  obtain ⟨ry,ly⟩ := hp.prices (hk y cy)
  obtain ⟨ax,bx,dx⟩ := hp.denom (hf x cx)
  obtain ⟨ay,by',dy⟩ := hp.denom (hf y cy)
  have h₁ := e.rH.square e.rh ht (mul_pos rx ax) (mul_pos ry ay)
  have h₂ := e.c.square e.M ht (mul_pos bx lx) (mul_pos by' ly)
  have h₃ := e.b.square e.N ht (mul_pos dx lx) (mul_pos dy ly)
  have hj : 0 ≤ p.j*(1-p.j) :=
    mul_nonneg hp.hj.1.le (by linarith only [hp.hj.2])
  have hh : p.total (f (mix t x y)) (k (mix t x y)) ≤
      mix t (p.total (f x) (k x)) (p.total (f y) (k y)) := by
    rw [hp.representation (hf _ hz) (hk _ hz), hp.representation (hf x cx) (hk x cx),
      hp.representation (hf y cy) (hk y cy)]
    refine (add_le_add (add_le_add (add_le_add h₁ (e.L t x y).le) (mul_le_mul_of_nonneg_left h₂ hj))
      h₃).trans (le_of_eq ?_)
    unfold Band.mix
    ring
  unfold Enough at *
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg p.U)).trans ?_
  convert mix_le ht hx hy using 1
  unfold Band.mix
  ring
end Along
end Tray

namespace Tray

theorem along_a (p : Tray) (g : ℝ) : Along p (fun _ => g) (fun z => z) := by
  have hJ : Flat p.J := by
    intro θ u v
    unfold J
    unfold Band.mix
    ring
  have he : Flat p.e := by
    intro θ u v
    unfold e
    rw [hJ θ u v]
    unfold Band.mix
    ring
  have hr : Flat p.r := by
    intro θ u v
    unfold r
    rw [he θ u v]
    unfold Band.mix
    ring
  have hl : Flat p.l := by
    intro θ u v
    unfold l
    rw [he θ u v]
    unfold Band.mix
    ring
  have hP : Flat p.P := hr
  have hE : Flat p.E := by
    intro θ u v
    unfold E
    rw [hr θ u v,hl θ u v]
    unfold Band.mix
    ring
  have htax : Flat p.tax := by
    intro θ u v
    unfold tax taxNum
    rw [hP θ u v]
    unfold Band.mix
    ring
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> intro θ u v <;> dsimp only
  · rw [hr θ u v]
    unfold Band.mix
    ring
  · rw [hr θ u v]
    unfold Band.mix
    ring
  · unfold small plain
    rw [hl θ u v,hE θ u v,hr θ u v,he θ u v,htax θ u v]
    unfold Band.mix
    ring
  · unfold first
    rw [hl θ u v,hE θ u v]
    unfold Band.mix
    ring
  · rw [hl θ u v]
    unfold Band.mix
    ring
  · unfold second
    rw [hl θ u v,hE θ u v]
    unfold Band.mix
    ring
  · rw [hl θ u v]
    unfold Band.mix
    ring

end Tray

namespace Tray

theorem along_g (p : Tray) (a : ℝ) : Along p (fun z => z) (fun _ => a) := by
  have hK : Flat p.K := by
    intro θ u v
    unfold K
    unfold Band.mix
    ring
  have hZ : Flat p.Z := by
    intro θ u v
    unfold Z
    rw [hK θ u v]
    unfold Band.mix
    ring
  have hR : Flat p.R := by
    intro θ u v
    unfold R
    rw [hZ θ u v]
    unfold Band.mix
    ring
  have hm : Flat p.m := by
    intro θ u v
    unfold m
    rw [hR θ u v]
    unfold Band.mix
    ring
  have hh : Flat p.h := by
    intro θ u v
    unfold h
    rw [hm θ u v]
    unfold Band.mix
    ring
  have hH : Flat p.H := by
    intro θ u v
    unfold H
    rw [hm θ u v]
    unfold Band.mix
    ring
  have hM : Flat p.M := by
    intro θ u v
    unfold M
    rw [hR θ u v]
    unfold Band.mix
    ring
  have hN : Flat p.N := by
    intro θ u v
    unfold N
    rw [hR θ u v]
    unfold Band.mix
    ring
  have hhr : Flat p.hr := by
    intro θ u v
    unfold hr
    rw [hZ θ u v,hm θ u v,hh θ u v]
    unfold Band.mix
    ring
  have hcr : Flat p.cr := by
    intro θ u v
    unfold cr
    rw [hZ θ u v]
    unfold Band.mix
    ring
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> intro θ u v <;> dsimp only
  · rw [hH θ u v]
    unfold Band.mix
    ring
  · rw [hh θ u v]
    unfold Band.mix
    ring
  · unfold small plain
    rw [hm θ u v,hhr θ u v,hcr θ u v]
    unfold Band.mix
    ring
  · unfold first
    rw [hR θ u v]
    unfold Band.mix
    ring
  · rw [hM θ u v]
    unfold Band.mix
    ring
  · unfold second
    rw [hR θ u v]
    unfold Band.mix
    ring
  · rw [hN θ u v]
    unfold Band.mix
    ring

end Tray

end Cool

end SplitHeat
end Dual
end
end Landau.Sharp
