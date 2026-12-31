module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Desk

/-!
Static posting pins
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {X E F G H I J K : N}

open Wings
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m n : Machine D.P}

namespace Voice

/-- Standard single pin: unit query, individual with charge c, windows
available at least to length l. Sale at unit pulse, and static. -/
structure Stamp (V : Voice D) (c l : ℝ) where
  x : Plug D.P .leaf
  p : V.Air .leaf
  live : V.live p = true
  col : V.col p = M.eye _
  w : ℝ
  sale : V.Sale p (1+M.a*c) w x
  le : l ≤ w
  fixed : D.L.Static x.stamp

structure Resident (V : Voice D) : Prop extends V.Regulated where
  stamp (c l : ℝ) : Nonempty (V.Stamp c l)

namespace Stamp

variable {c l : ℝ} (s : V.Stamp c l)

lemma query : D.L.query s.x = M.eye _ := s.sale.query.trans s.col

lemma charge : D.L.charge s.x.stamp = c :=
  mul_left_cancel₀ M.a_pos.ne' (add_left_cancel s.sale.width)

lemma individual : D.L.spread s.x.stamp = false := s.sale.individual

lemma window {r} (hr : 0 ≤ r) (hl : r ≤ l) : D.L.InRange s.x.stamp (.inr (0,r)) :=
  ⟨s.individual,le_rfl,hr,hl.trans (s.le.trans s.sale.payout.ge)⟩

def cashier (v : V.Regulated) (hn : D.Green n) (f : Unit ↪ n.A.pos) : Desk V n :=
  ⟨v,hn,_,s.p,s.live,f⟩

end Stamp
end Voice
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
