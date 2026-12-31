module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node

/-! # Compatibility condition for a tower over a tower -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Tower
open AG

variable {k : Type} [Field k] {A : Type} [Preorder A]

structure Bundle (D T : Tower k A) (f : ∀ a, (D.obj a).Map (T.obj a)) : Prop where
  strict (a) : (f a).Strict
  cart {a b} (h : a ≤ b) (Y : Node k) (u : Y.Map (D.obj a)) (v : Y.Map (T.obj b))
    (e : (u.trans (f a)).Agrees (v.trans (T.step h))) :
    ∃ w : Y.Map (D.obj b), (w.trans (D.step h)).Agrees u ∧ (w.trans (f b)).Agrees v

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Tower
