module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cable.Socket.Gain
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Price

/-!
# Price stickers and certificates

Nominal value over the first-level groupoid. Later we identify this price
via the determinant at a desk, on the full groupoid. Also a syntactic
certificate for the adjustment due to a further pass; this way definitions
using the price do not need to depend on determinant theory.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory AG _root_.OAI.NumberTheory.Langlands.Witt
open scoped TensorProduct

namespace Cable.Pass

variable {k : Type} [CommRing k] {p : ℕ} [Fact p.Prime] [ZeroCast k p]
  {X : Space k} {G : GD X} {n : ℕ} {E : Type} {a b : Socket p G n E}

/-- A syntactic certificate of the fee, to avoid a large transitive
dependency on determinant theory. -/
inductive Clerk :
    {a b : Socket p G n E} → Pass a b → ℚ ⊗[ℤ] EPic G → Prop
  | integral {a b : _} {v : Pass a b} (hv : v.Narrow 0) : Clerk v 0
  | gain {a : _} {e : _} {j : _} (w : Socket.Gain a e j) : Clerk w.pass (1 ⊗ₜ[ℤ] w.c.line.cls)
  | comp {a b c : _} {v : Pass a b} {w : Pass b c} {q r : _}
    (hv : Clerk v q) (hw : Clerk w r) : Clerk (v.comp w) (q+r)
  | symm {a b : _} {v : Pass a b} {q : _} (hv : Clerk v q) : Clerk v.symm (-q)

lemma Clerk.refl (a : Socket p G n E) : Clerk (refl a) 0 :=
  .integral narrow_refl

end Cable.Pass

namespace Wall.Shape

variable {R : Roster} (S : Shape R)

def deskPrice (i : R.I) {b} (d : (S.profile i).Desk b) :
    ℚ ⊗[ℤ] EPic (S.gd 1) :=
  (S.profile i).sticker R.p (fun j => S.panelPrice ⟨i, j⟩) d

lemma vertexSticker (i : R.I) :
    (S.profile i).vertexSticker R.p (fun j => S.panelPrice ⟨i, j⟩) = S.vertexPrice i := by
  symm
  apply Profile.eq_vertexSticker _ _ _ (Fact.out : R.p.Prime).one_lt _ (S.vertexPrice_cycle i)
  intro j
  rw [vertexPrice_succ, add_sub_cancel_left]

lemma deskPrice_none (i : R.I) (d : (S.profile i).Desk none) :
    S.deskPrice i d = S.vertexPrice i d.1 + S.vertexPrice i d.2 := by
  rw [deskPrice, Profile.sticker, S.vertexSticker]

lemma deskPrice_some (i : R.I) (j : (S.profile i).Aux)
    (d : (S.profile i).Desk (some j)) :
    S.deskPrice i d = if (d : Bool) then S.auxPrice i j else 0 := rfl

end Wall.Shape

end OAI.NumberTheory.Langlands.LatticeModifications
