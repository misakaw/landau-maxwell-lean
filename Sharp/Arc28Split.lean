module
public import Sharp.Arc28Evaluate
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}

open PlaneHeat

def split0 (x z i j : ℝ) (M : Vector) :=
  (1/2*i^2*x^4*z^2+1/2*j^2*x^4*z^2)*M .k1+
  (x^2*z^2)*M .kcc+
  (-i*x^3*z^2+j*x^3*z^2)*M .kc+
  (x^2*z^2)*M .kdd

def split1 (x z i j : ℝ) (M : Vector) :=
  (-i*x^2*z^2-j*x^2*z^2)*M .kcc+
  (-2*x^3*z)*M .kcm+
  (-i*x^2*z^2-j*x^2*z^2)*M .kdd+
  (-2*x^3*z)*M .kdn+
  (i*x^4*z-j*x^4*z)*M .km

def split2 (x z i j : ℝ) (M : Vector) :=
  (z^2)*M .kcccc+
  (i*x*z^2-j*x*z^2)*M .kccc+
  (2*z^2)*M .kccdd+
  (-i^2*x^2*z^2-j^2*x^2*z^2)*M .kcc+
  (i*x*z^2-j*x*z^2)*M .kcdd+
  (i*x^3*z+j*x^3*z)*M .kcm+
  (z^2)*M .kdddd+
  (-3/4*i^2*x^2*z^2-1/2*i*j*x^2*z^2-3/4*j^2*x^2*z^2)*M .kdd+
  (i*x^3*z+j*x^3*z)*M .kdn+
  (x^4)*M .kmm+
  (x^4)*M .knn

def split3 (x z i j : ℝ) (M : Vector) :=
  (i*z^2+j*z^2)*M .kcccc+
  (-2*x*z)*M .kcccm+
  (2*i*z^2+2*j*z^2)*M .kccdd+
  (-2*x*z)*M .kccdn+
  (-i*x^2*z+j*x^2*z)*M .kccm+
  (-2*x*z)*M .kcddm+
  (i*z^2+j*z^2)*M .kdddd+
  (-2*x*z)*M .kdddn+
  (-i*x^2*z+j*x^2*z)*M .kddm

def split4 (x z i j : ℝ) (M : Vector) :=
  (1/2*i^2*z^2+1/2*j^2*z^2)*M .kcccc+
  (-i*x*z-j*x*z)*M .kcccm+
  (3/4*i^2*z^2+1/2*i*j*z^2+3/4*j^2*z^2)*M .kccdd+
  (-i*x*z-j*x*z)*M .kccdn+
  (x^2)*M .kccmm+
  (-x^2)*M .kccnn+
  (-i*x*z-j*x*z)*M .kcddm+
  (4*x^2)*M .kcdmn+
  (1/4*i^2*z^2+1/2*i*j*z^2+1/4*j^2*z^2)*M .kdddd+
  (-i*x*z-j*x*z)*M .kdddn+
  (-x^2)*M .kddmm+
  (x^2)*M .kddnn

def quartic (r a b c d e : ℝ) := a + r*b + r^2*c + r^3*d + r^4*e

set_option maxHeartbeats 12000000 in
theorem split_cov (x z r i j : ℝ) (M : Vector) :
    projCov x r (-x*z*i) (z*(1+i*r)) (-x*r) (z*(1+(i+j)*r/2))
      (-x*r) (-x*z*j) (-z*(1+j*r)) (x*r) M =
    quartic r (split0 x z i j M) (split1 x z i j M) (split2 x z i j M)
      (split3 x z i j M) (split4 x z i j M) := by
  unfold projCov quartic split0 split1 split2 split3 split4
  ring

theorem cov_split (q y : ℝ) (M : Vector) :
    covForm q y M =
      let x := loss q
      let r := amp x y
      let z := omega q
      let i := 2*j₁ q-1
      let j := 2*j₂ q-1
      quartic r (split0 x z i j M) (split1 x z i j M) (split2 x z i j M)
        (split3 x z i j M) (split4 x z i j M) := by
  dsimp only [covForm]
  rw [← split_cov]
  unfold amp
  congr 1 <;> ring

#print axioms cov_split

end Arc

end
end Landau.Sharp
