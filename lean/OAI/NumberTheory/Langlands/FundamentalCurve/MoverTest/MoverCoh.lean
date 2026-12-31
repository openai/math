module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MoverTest.MoverWire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Tensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Recognizing a mover
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MoverTest

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

variable {R S : Arith} {W : Ac.{0}} [Tensor W] {F : TFun W R.B} {G : TFun W S.B}
  {m : AddMap R S} {D : S.C}

section

variable (F)

private def wire (P : W) : AddMap R R := (F.bundle P).tensorRight

private def gather (P Q : W) :
    AT ((wire F P).c.seq (wire F Q).c) (wire F (P ⊗ₒ Q)).c where
  app X := (F.gather X P Q).hom
  natural f := gather_nat F f P Q

private def drop : AT (wire F (tUnit W)).c (AF.id R.C) where
  app X := (F.dropWire X).hom
  natural f := drop_nat F f

private def arrow {P Q} (g : Mor P Q) : AT (wire F P).c (wire F Q).c where
  app X := X ◁ₐ (c F).map g
  natural := by
    intro X Y f
    change f ▷ₐ c F P ≫ₐ Y ◁ₐ (c F).map g =
      X ◁ₐ (c F).map g ≫ₐ f ▷ₐ c F Q
    erw [wr_seq_wl, wl_seq_wr]

end

namespace Starts

variable {j : BaseIso F G m D} {v : m.Mover F G}
private def move (h : Starts j v) (P) :
    AT ((wire F P).c.seq m.c) (m.c.seq (wire G P).c) where
  app X := v.app X P
  natural f := h.nat f P

variable [BasedUniqueAPI] {close : Bool}

private theorem agree (hg : F.FormGenerates close) (m n : AddMap R S)
    (a b : AT m.c n.c)
    (hw : ∀ X, a.app (c F X) = b.app (c F X)) (X) :
    a.app X = b.app X :=
  congrArg (fun f => AT.app f X) (BasedUniqueAPI.at_ext m n hg hw)

variable (h : Starts j v) (hg : F.FormGenerates close)

include h hg

public theorem coh : v.Coh where
  iso := h.iso
  natural := by
    intro X Y P Q f g
    have : m.c.map (X ◁ₐ (c F).map g) ≫ₐ v.app X Q =
        v.app X P ≫ₐ m.c X ◁ₐ (c G).map g :=
      agree hg ((wire F P).seq m) (m.seq (wire G Q))
        (((arrow F g).post m.c).seq (h.move Q))
        ((h.move P).seq ((arrow G g).pre m.c))
        (fun _ => h.spectator_wire _ g) X
    change m.c.map (f ⊗ₐ (c F).map g) ≫ₐ v.app Y Q =
      v.app X P ≫ₐ m.c.map f ⊗ₐ (c G).map g
    erw [← wl_seq_wr, m.c.map_seq, Mor.seq_assoc, h.nat, raₐ% this, wl_seq_wr]
  unit X :=
    agree hg ((wire F (tUnit W)).seq m) m
      ((drop F).post m.c) ((h.move _).seq ((drop G).pre m.c))
      h.unit_wire X

  assoc X P Q :=
    agree hg (((wire F P).seq (wire F Q)).seq m) (m.seq (wire G _))
      (((gather F P Q).post m.c).seq (h.move (P ⊗ₒ Q)))
      (((h.move Q).pre (wire F P).c).seq
        (((h.move P).post (wire G Q).c).seq ((gather G P Q).pre m.c)))
      (fun _ => h.assoc_wire _ P Q) X

public theorem map {n : AddMap R S} {E : S.C} {k : BaseIso F G n E}
    {u : n.Mover F G} (h' : Starts k u) (α : AT m.c n.c) (f : Mor D E)
    (sq : ∀ X, α.app (c F X) ≫ₐ k.app X = j.app X ≫ₐ c G X ◁ₐ f)
    (Y P) :
    α.app _ ≫ₐ u.app Y P =
      v.app Y P ≫ₐ α.app Y ▷ₐ c G P :=
  agree hg ((wire F P).seq m) (n.seq (wire G P))
    ((α.pre (wire F P).c).seq (h'.move P))
    ((h.move P).seq (α.post (wire G P).c))
    (fun _ => h.map_wire h' α f sq _ P) Y

end Starts

private theorem cross (F : TFun W R.B) (X P : W) :
    (tBraid (c F X) (c F P)).hom ≫ₐ ((c F).mul P X).hom =
      ((c F).mul X P).hom ≫ₐ (c F).map (tBraid X P).hom :=
  ((c F).braid ..).symm

/-- Start mover via left comparisons on spectator wires. -/
public theorem of_left (j : BaseIso F G m D)
    (h : ∀ P : W, ∃ α : AI ((tLeft (c F P)).seq m.c) (m.c.seq (tLeft (c G P))),
      ∀ X : W,
        (α.app (c F X)).hom ≫ₐ c G P ◁ₐ j.app X ≫ₐ
          ((tAssoc ..).inv ≫ₐ ((c G).mul P X).hom ▷ₐ D) =
        m.c.map ((c F).mul P X).hom ≫ₐ j.app (P ⊗ₒ X)) :
    ∃ v, Starts j v := by
  choose a ha using h
  let e (Y : R.C) (P : W) : Mor (m.c (c F P ⊗ₒ Y)) (c G P ⊗ₒ m.c Y) :=
    ((a P).app Y).hom
  let v : m.Mover F G := ⟨fun Y P =>
    m.c.map (tBraid Y (c F P)).hom ≫ₐ
      e Y P ≫ₐ (tBraid (c G P) (m.c Y)).hom⟩
  refine ⟨v, ?_, ?_, ?_⟩
  · exact fun Y P => (m.c.map_isIso (tBraid Y (c F P)).hom_isIso).seq
      (((a P).app Y).hom_isIso.seq (tBraid (c G P) (m.c Y)).hom_isIso)

  · intro Y Z f P
    have eq : m.c.map (c F P ◁ₐ f) ≫ₐ e Z P =
        e Y P ≫ₐ c G P ◁ₐ m.c.map f := (a P).natural f
    simp only [v, Mor.seq_assoc]
    erw [← raₐ% m.c.map_seq, tBraid_nat, raₐ% m.c.map_seq, raₐ% eq, tBraid_nat]
  · intro X P
    let w : IsoA (c G P ⊗ₒ (c G X ⊗ₒ D)) (c G (P ⊗ₒ X) ⊗ₒ D) :=
      (tAssoc ..).symm.trans (((c G).mul P X).tensor (.refl D))
    have k : e (c F X) P ≫ₐ c G P ◁ₐ j.app X =
        j.pair P X ≫ₐ (tAssoc ..).hom := by
      have k' : e (c F X) P ≫ₐ c G P ◁ₐ j.app X ≫ₐ w.hom =
          m.c.map ((c F).mul P X).hom ≫ₐ j.app (P ⊗ₒ X) := ha P X
      have k'' := (raₐ% k') w.inv
      rw [w.hom_inv, Mor.seq_aid] at k''
      simp only [BaseIso.pair, BaseIso.word, Mor.seq_assoc]
      exact k''
    have cr : m.c.map (tBraid (c F X) (c F P)).hom ≫ₐ j.pair P X =
        j.pair X P ≫ₐ (tBraid (c G X) (c G P)).hom ▷ₐ D :=
      j.word_nat (cross F X P) (cross G X P)
    simp only [v, Mor.seq_assoc, tSwapRight_hom]
    erw [← tBraid_nat, raₐ% k, raₐ% cr]

end OAI.NumberTheory.Langlands.FundamentalCurve.MoverTest
