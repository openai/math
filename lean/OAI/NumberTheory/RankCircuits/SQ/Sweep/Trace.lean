/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Sweep.Statement

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} (q : Sweep k I)

/-- Per-activation tax rate. -/
def j (i) := z.G.res (k.tax (q.s i))

/-- Euler budget. -/
def slack := ∑ i, q.p i * (2 * q.j i + 3 * q.κ * z.G.res q.A * q.μ i)

theorem j_ok (i) : UnitOf k (q.j i) (k.tax (q.s i)) := by
  unfold j
  xrtrop only [q.good i]

theorem _root_.OAI.NumberTheory.RankCircuits.SQ.Fixture.self_le_tax (a : Fixture z) (s : Slot) :
    s.mu * s.nu ≤ a.tax s := by
  have m : s.mu ≤ s.t := mul_le_of_le_one_right s.t_pos.le s.ell_lt.le
  have c : 2 ≤ a.K := by unfold Fixture.K; xtrop only [z.bound_K0]
  rw [Fixture.tax]
  cash only [mul_le_mul_of_nonneg_right c s.self_pos.le,
    mul_le_mul_of_nonneg_right m s.nu_pos.le,s.self_bounds.1]

theorem self_le (i) : q.μ i * q.ν i ≤ q.j i := by
  unfold μ ν j
  rw [← Scale.res_mul (by xtrop only [q.good i]) (by xtrop only [q.good i])]
  apply (Scale.res_le_iff (by xtrop only [q.good i]) (by xtrop only [q.good i])).mpr
  xtrop -triggers only [k.self_le_tax (q.s i)]

/-- Cross rate. -/
def joint (i j) := q.α i * q.α j * q.μ i * q.ν j

theorem joint_ok (i j) :
    UnitOf k (q.joint i j) (q.alpha i * q.alpha j * (q.s i).mu * (q.s j).nu) := by
  unfold joint
  xrtrop only [q.α_ok i,q.α_ok j,q.μ_ok i,q.ν_ok j]

variable [Soundness]

namespace Run
variable {q} (u : q.Run) (d : I → q.game.D)

/-- Trace allowance when i contributes vertically and j horizontally. -/
def pair (i j) :=
  q.r i * q.r j + u.vertical i (d i) * q.r j + q.r i * u.horizontal j (d j)

/-- Total trace allowance. -/
def trace := ∑ i, ∑ j, q.joint i j * u.pair d i j

theorem pair_bounds (i j) :
    -(q.r i * q.r j) ≤ u.pair d i j ∧ u.pair d i j ≤ 3 * q.r i * q.r j := by
  unfold pair
  have h (x y z : z.G.R) (a : |x| ≤ y) (n : 0 ≤ z) : |x*z| ≤ y*z := by
    rw [abs_mul,abs_of_nonneg n]; gcongr
  have n (i) : 0 ≤ q.r i := (q.circle i).res_nonneg
  have v := abs_le.mp (h _ _ _ (u.vert_bound i (d i)) (n j))
  have g := abs_le.mp (h _ _ _ (u.hor_bound j (d j)) (n i))
  constructor
  · linear_combination v.1 + g.1
  · linear_combination v.2 + g.2

private theorem allowance_eq (i) :
    (∑ j, q.joint i j * u.pair d i j)
      = q.α i * (q.H * q.μ i * (u.vertical i (d i) + q.r i))
        + q.α i * q.μ i * q.r i * (∑ j, q.α j * q.ν j * u.horizontal j (d j)) := by
  rw [q.H_sum]
  focus_sum
  intro j
  unfold joint pair p
  ring

/-- Restoring the debit to actual expense, using trace balance. -/
theorem restore [Tight] (p : u.Paid) (i) :
    (q.α i * (u.expense i (d i) - u.debit i (d i))).val
      ≤ₐ[k.g.v]
      ((∑ j, q.joint i j * u.pair d i j) +
        q.α i * q.μ i * q.r i * (q.κ * z.G.res q.A)).val := by
  rw [u.allowance_eq,debit,sub_sub_cancel]
  have t : u.Z.ntr ≤ z.G.res q.A :=
    (le_abs_self _).trans (u.Z.abs_ntr_le.trans
      ((q.tape.box u.grid).nnorm q.tape.mod q.span_ok.1.le))
  have b := u.balance d p
  unfold thrust at b
  generalize q.α i * (q.H * _ * _) = y
  have k0 : 0 ≤ q.κ := q.speeds.pos.le
  have n : 0 ≤ q.α i * q.μ i * q.r i ∧ k.g.Mod (q.α i * q.μ i * q.r i).val := by
    xrtrop only [q.α_ok i,q.μ_ok i,q.r_ok i]
  rw [add_assoc,← mul_add]
  generalize q.α i * q.μ i * q.r i = x at n ⊢
  xrtrop only [mul_le_mul_of_nonneg_left t k0,b,n]

end Run

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep
