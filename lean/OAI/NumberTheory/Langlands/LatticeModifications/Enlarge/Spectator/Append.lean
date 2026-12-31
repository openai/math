module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Spectator.Formula
public import OAI.NumberTheory.Langlands.LatticeModifications.Encore.Note
import OAI.NumberTheory.Langlands.ATBasic

/-!
# Reading with another spectator appended

Compare Paper 4, `pairing` lines 325–330.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Spectator

open scoped Ac
open ActionA Encore

variable {S D E : Ac.{0}} [Tensor S]
  {x : ActionA D S} {y : ActionA E S} {F : AF S E} {W : D} {w : AF S D}
  {Γ : AF D E} {X : S}
  {β : AI w (x.left W)} {m : x.ModData y Γ} {z : (regular S).ModData y F}
  {e : IsoA (F X) (Γ W)}
  {r : ∀ b : S, IsoA (F (X ⊗ₒ b)) (Γ (w b))}

lemma represents_iff :
    Represents β m z e r ↔
      ∀ b, Γ.map (β.app b).hom ≫ₐ overtone m z e.inv b = (r b).inv := by
  refine forall_congr' fun b => ?_
  rw [← Mor.seq_assoc]
  change (_ = (clef m z e.symm b).inv) ↔ (_ ≫ₐ (clef m z e.symm b).hom = _)
  rw [IsoA.hom_seq_eq_iff, IsoA.seq_hom_eq_iff]

/-- Associated comparison for an append to any spectator source. -/
def append (β : AI w (x.left W)) (b c : S) :
    IsoA (x (w b) c) (w (b ⊗ₒ c)) :=
  ((x.right c).iso (β.app b)).trans <|
    (x.assoc W b c).trans (β.app (b ⊗ₒ c)).symm

lemma append_natural {b c b' c' : S} (f : Mor b b') (g : Mor c c') :
    x.map (w.map f) g ≫ₐ (append β b' c').hom =
      (append β b c).hom ≫ₐ w.map (f ⊗ₐ g) := by
  have step :
      x.map (w.map f) g ≫ₐ x.map (β.app b').hom (aid c') =
      x.map (β.app b).hom (aid c) ≫ₐ x.map (x.map (aid W) f) g := by
    rw [← x.map_seq, ← x.map_seq, β.natural, Mor.seq_aid, Mor.aid_seq]
    rfl
  unfold append
  simp only [IsoA.trans_hom, IsoA.symm_hom, Mor.seq_assoc]
  erw [raₐ% step, raₐ% x.assoc_nat, ← β.inv_natural]
  rfl

/-- Reading induced by appending `c` via the action at the given reading
for `b` agrees, up to reassociation on both sides, with the given reading
for `b ⊗ c`. -/
lemma Represents.append_read (h : Represents β m z e r) (b c : S) :
    Γ.map (append β b c).hom ≫ₐ (r (b ⊗ₒ c)).inv =
      overtone m z (r b).inv c ≫ₐ F.map (tAssoc X b c).hom := by
  have step :
      Γ.map (x.map (β.app b).hom (aid c)) ≫ₐ overtone m z (overtone m z e.inv b) c =
        overtone m z (r b).inv c := by
    have eq : Γ.map (β.app b).hom ≫ₐ overtone m z e.inv b = (r b).inv ≫ₐ aid _ :=
      (represents_iff.mp h b).trans (Mor.seq_aid _).symm
    rw [overtone_change m z rfl eq, Active.wr_aid, Mor.seq_aid]
  rw [← represents_iff.mp h, ← raₐ% Γ.map_seq]
  unfold append
  rw [IsoA.trans_hom, IsoA.trans_hom, IsoA.symm_hom,
    Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid,
    Γ.map_seq, Mor.seq_assoc, overtone_join, ← Mor.seq_assoc]
  exact congrArg (· ≫ₐ _) step

/-- Thus one can see a battery comparison in terms of the given readings. -/
lemma Represents.battery (h : Represents β m z e r)
    {A : Active F} {b c : S} {f : Mor (F (tUnit S)) (F c)}
    {u : Mor (x (w b) (tUnit S)) (x (w b) c)}
    (p : Note m z A (r b).inv f u) :
    Γ.map ((x.unit (w b)).inv ≫ₐ u ≫ₐ (append β b c).hom) ≫ₐ (r (b ⊗ₒ c)).inv =
      (r b).inv ≫ₐ F.map (tRUnit _).inv ≫ₐ A.wl _ f ≫ₐ F.map (tAssoc X b c).hom := by
  rw [← Mor.seq_assoc (x.unit (w b)).inv, Γ.map_seq, Mor.seq_assoc, h.append_read, raₐ% p.ring]

/-- Forward version of the append formula, starting with the realization
of `X ⊗ b` acted on by `c`. -/
lemma Represents.append_move (h : Represents β m z e r) (b c : S) :
    (z.zip _ c).hom ≫ₐ F.map (tAssoc X b c).hom ≫ₐ (r (b ⊗ₒ c)).hom =
      y.map (r b).hom (aid c) ≫ₐ (m.move _ _).hom ≫ₐ Γ.map (append β b c).hom := by
  apply (r (b ⊗ₒ c)).inv_isIso.cancel_right.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid,
    Mor.seq_assoc, Mor.seq_assoc, h.append_read]
  change _ = _ ≫ₐ _ ≫ₐ ((m.move _ _).inv ≫ₐ y.map _ _ ≫ₐ _) ≫ₐ _
  rw [Mor.seq_assoc, IsoA.hom_inv_seq, Mor.seq_assoc,
    ← raₐ% y.map_seq, IsoA.hom_inv, Mor.seq_aid, y.map_aid, Mor.aid_seq]

/-- Thus one can read the genuine amplification of a partial arrow
out of a spectator source (`pairing` line 620). Here we show the
formula for any arrow, even without a positivity or quotient
assumption. -/
lemma Represents.append_arrow (h : Represents β m z e r) {b : S}
    {T} (f : Mor (w b) T) (c : S) :
    (z.zip _ c).hom ≫ₐ F.map (tAssoc X b c).hom ≫ₐ
        (r (b ⊗ₒ c)).hom ≫ₐ Γ.map ((append β b c).inv ≫ₐ x.map f (aid c)) =
      y.map ((r b).hom ≫ₐ Γ.map f) (aid c) ≫ₐ (m.move T c).hom := by
  rw [raₐ% h.append_move, ← Γ.map_seq, IsoA.hom_inv_seq,
    ← m.natural, ← raₐ% y.map_seq, Mor.seq_aid]

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Spectator
