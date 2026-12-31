module

public import OAI.NumberTheory.Langlands.WireSys.WireBasic

/-!
# Discrepancy of two cuts

In a non-independent wire system there is the discrepancy (excess
intersection rank of cylinders). A cut is `Semiflat` if it has nonpositive
discrepancy against everything, even on other wires.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

variable {C : Ac} [Tensor C] (S : WireSys C) {X Y : C}

/-- Discrepancy: excess intersection rank. -/
def discrepancy (p : S.pred X) (q : S.pred Y) : ℝ :=
  rk (S.ten.rect p q) - rk p * rk q

theorem discrepancy_eq_zero_iff {p : S.pred X} {q : S.pred Y} :
    S.discrepancy p q = 0 ↔ rk (S.ten.rect p q) = rk p * rk q :=
  sub_eq_zero

/-- Nonpositive discrepancy against everything. -/
def Semiflat (q : S.pred Y) : Prop := ∀ {X} (p : S.pred X), S.discrepancy p q ≤ 0

end OAI.NumberTheory.Langlands.WireSys
