module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Coin


/-!
# Solo laws
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable [Ready t] [Serre.Available.{0}]
variable {A B : Shape} {ι κ : Type}
variable (m n : Machine (palette T))

open Board Sum

section
variable {σ τ : Type} {X Y Z : World R clock}
  {p : Board T.d ι X} {q : Board T.d κ Y} {r : Board T.d σ Z}

def leanIndex (e : ι ⊕ κ ≃ σ) : (ι ⊕ τ) ⊕ κ ≃ σ ⊕ τ :=
  (Equiv.sumAssoc ..).trans <|
    (Equiv.sumCongr (.refl _) (Equiv.sumComm ..)).trans <|
      (Equiv.sumAssoc ..).symm.trans (e.sumCongr (.refl _))

lemma Board.Move.leanRight {f : IsoA (X ⊗ₒ Y) Z} {e} (h : (p.pair q).Move r f e)
    {W} (s : Board T.d τ W) :
    ((p.pair s).pair q).Move (r.pair s) (leanRight f) (leanIndex e) :=
  (Move.assoc ..).trans <|
    ((Move.refl _).pair (Move.braid ..)).trans <|
      (Move.assoc ..).symm.trans (h.pair (.refl _))

end

variable {J : Type} [Fintype J]

namespace Coin
variable (C : Coin T J)


lemma solo (x : m.A.pos) :
    C.badge.solo m x = ((deck m).pair C.board).eval
      ((play m).relabel inl ⊓ C.mark (inl (inl x)) inr) := rfl

lemma sub (x : m.A.pos) :
    C.badge.solo m x ≤ ((scene T).rel m).tensor ⊤ := by
  rw [rel, tensor_left _ C.board, solo]
  exact Board.mono _ inf_le_left

lemma iso {m n : Machine (palette T)} (e : m.Iso n) (x) :
    (e.coh.hom ▷ₐ C.badge.coin).push (C.badge.solo m x) = C.badge.solo n (e.a x) := by
  rw [solo, solo]
  refine (((iso_move e).pair (Move.refl C.board)).eval _).trans ?_
  rw [← iso_play e]
  simp only [Rule.relabel_inf, Rule.relabel_relabel, relabel_mark]
  rfl

lemma pair (x) :
    (leanRight (m.onPair n)).hom.push ((C.badge.solo m x).tensor ((scene T).rel n)) =
      C.badge.solo (m.pair n) (inl x) := by
  rw [solo,rel,tensor_eval, ((pair_move m n).leanRight C.board).eval, solo, ← pair_play]
  simp only [Rule.relabel_relabel, Rule.relabel_inf, relabel_mark]
  rw [inf_right_comm]
  rfl

end Coin
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
