module
public import Sharp.SplitHeat29TangentSide
public import Sharp.SplitHeat29TangentWindow
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Tangent
open Turn Two Landau.Velocity.Walk BeamModel
variable {i j k : Fin d} {T δ : ℝ} {G : Profile} {p : Space d}

variable {τ σ ρ : ℕ → ℝ} {z y : ℝ}

def nakedH (d : ℕ) (s : ℝ) := Line.top d s (Orbit.clock.u s) 0
def nakedC (d : ℕ) (s : ℝ) := Line.low d s (Orbit.clock.u s) 0

def priceH (d : ℕ) (t : ℝ) :=
  hotWeight t*(Fh d t-hotFloor d t (top d t t))+
    2*(Nh d t-nakedH d t*Vh d t)/Line.cap d t

def priceC (d : ℕ) (t : ℝ) :=
  coldWeight t*(Fc d t-coldFloor d t (low d t t))+
    2*(Nc d t-nakedC d t*Vc d t)/E d t

def price (d : ℕ) (t : ℝ) := priceH d t+order d*priceC d t

theorem priceH_scale (d : ℕ) (ht : 0 < t) :
    t*priceH d t =
      aS d t t/12*((top d t t+1)*(Vh d t/t)-2*(Nh d t/t))+
      2*(Nh d t/t-nakedH d t*(Vh d t/t))/(Line.cap d t/t^2) := by
  rw [priceH,← Fh_eq,show aS d t t = (top d t t-1)/t from rfl]
  unfold hotFloor hotWeight
  have he : 2*(Nh d t/t-nakedH d t*(Vh d t/t))/(Line.cap d t/t^2) =
      t*(2*(Nh d t-nakedH d t*Vh d t)/Line.cap d t) := by
    rw [div_div_eq_mul_div]
    field_simp
  rw [he,mul_add]
  congr 1
  field_simp
  ring

theorem priceC_scale (d : ℕ) (ht : 0 < t) :
    t*priceC d t =
      ((Fc d t-coldFloor d t (1/2))/t +
        dS d t t*((low d t t+1/2)*Vc d t-2*Nc d t))/4+
      2*(Nc d t-nakedC d t*Vc d t)/(E d t/t) := by
  rw [priceC,show dS d t t = (low d t t-1/2)/t from rfl]
  unfold coldFloor coldWeight
  rw [mul_add,div_div_eq_mul_div]
  field_simp
  ring

theorem terminal_window (ht : Tendsto τ atTop (𝓝[>] (0:ℝ))) (hp : ∀ m, 0 < τ m) :
    Window τ τ τ 1 1 := by
  have hh : Tendsto (fun m => τ m/τ m) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun m => (div_self (hp m).ne').symm)
  exact ⟨⟨ht,fun m => ⟨hp m,le_rfl⟩,hh⟩,hh⟩

#print axioms priceH_scale
#print axioms priceC_scale

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
