module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet.Good.Yielding
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Order.Field

/-!
# Combining finance estimates

G: nominal harvest at scale 1.
R: upper bound on mass at scale 1.
t: loss aperture in room (slightly above the intended aperture).
e: allowed error portion.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet

open Filter Topology

variable {b : Buffet} {G R t e : ℝ}

structure Funds (b : Buffet) (G R t e : ℝ) : Prop extends b.Good where
  room_c : 2*b.N ≤ b.c*b.γ
  room_hot : 2*b.hot ≤ b.c*b.γ
  error : 0 < e
  through : 2*t < b.get
  timed : b.Z * b.q ≤ b.D
  shedding : b.trim * R ≤ b.B^3 * (b.hot * e)
  loss : b.n * (b.B⁻¹ * R) ≤ e
  discount : (2*b.n+1)*(2*(b.B⁻¹*G)) ≤ e

lemma Clean.scale (g : b.Clean) (x) : (b.scale x).Clean :=
  ⟨g.count,g.tension,g.hot,g.room,g.large,g.width⟩

lemma Clean.funds (g : b.Clean)
    (c : 2*b.N ≤ b.c*b.γ) (h : 2*b.hot ≤ b.c*b.γ) (G R t : ℝ) (p : 0 < e) :
    ∀ᶠ x in atTop, (b.scale x).Funds G R t e := by
  have room : Tendsto (fun x => b.c*x) atTop atTop :=
    tendsto_id.const_mul_atTop g.large
  have day : Tendsto (fun x : ℝ => x^(2*b.n+4)) atTop atTop :=
    tendsto_pow_atTop (by omega)
  have earned : Tendsto (fun x : ℝ => x^3 * (b.hot*e)) atTop atTop :=
    (tendsto_pow_atTop (by decide)).atTop_mul_const (mul_pos g.hot p)
  filter_upwards [eventually_ge_atTop 2,room.eventually (eventually_gt_atTop (2*t)),
    day.eventually (eventually_ge_atTop (b.Z * b.q)),
    earned.eventually (eventually_ge_atTop (b.trim*R)),
    ((tendsto_inv_atTop_zero.mul_const R).const_mul (b.n:ℝ)).eventually
      (ge_mem_nhds (by simpa only [zero_mul,mul_zero] using p)),
    (((tendsto_inv_atTop_zero.mul_const G).const_mul 2).const_mul (2*(b.n:ℝ)+1)).eventually
      (ge_mem_nhds (by simpa only [zero_mul,mul_zero] using p))]
    with x k l m n r s
  exact ⟨⟨g.scale x,k⟩,c,h,p,l,m,n,r,s⟩

namespace Funds
variable (f : b.Funds G R t e) {ρ : ℝ}
include f

lemma roomy (h : 0 < ρ) : b.ceiling ρ ≤ b.get * b.room ρ :=
  f.toGood.roomy h f.room_c f.timed

lemma shrinks (h : 0 < ρ) : (1-b.δ)*b.get ≤ b.get - b.fee ρ / b.room ρ :=
  f.shrink h f.room_hot


lemma fit (h : 0 < ρ) : t < b.get - b.fee ρ / b.room ρ := by
  refine lt_of_lt_of_le ?_ (f.shrinks h)
  linarith only [f.through, mul_le_mul_of_nonneg_right f.tiny f.get.le]

lemma pay (h : 0 < ρ) {m} (mass : m ≤ b.B^b.n * R) :
    b.floor ρ * m ≤ b.long ρ * e :=
  f.shed h f.error.le mass f.shedding

lemma fate {harvest} (p : 0 ≤ harvest) (k : harvest ≤ b.B^b.n * G) :
    harvest - 2*e ≤ Point.discount b.n b.δ * ((1-b.δ)^b.n * harvest - e) :=
  f.earned p k f.discount f.error.le le_rfl

end Funds
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet
