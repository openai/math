module

public import OAI.NumberTheory.Langlands.GatherSwap
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Recognizing a mover: coherence on wires
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MoverTest

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

variable {R S : Arith} {W : Ac} [Tensor W] {F : TFun W R.B} {G : TFun W S.B}
  {m : AddMap R S} {D : S.C}

section

variable (F)

/-- Compose with the strict forgetful tensor functor. -/
abbrev c (F : TFun W R.B) : TFun W R.C where
  toAF := F.toAF.seq R.obj
  mul X Y := R.obj.iso (F.mul X Y)
  unit := R.obj.iso F.unit
  mul_nat f g := F.mul_nat f g
  assoc X Y Z := F.assoc X Y Z
  braid X Y := F.braid X Y
  lunit X := F.lunit X
  runit X := F.runit X

theorem gather_nat {X Y} (f : Mor X Y) (P Q) :
    (f ▷ₐ c F P) ▷ₐ c F Q ≫ₐ (F.gather Y P Q).hom =
      (F.gather X P Q).hom ≫ₐ f ▷ₐ c F (P ⊗ₒ Q) := by
  change _ ≫ₐ (tAssoc Y (c F P) (c F Q)).hom ≫ₐ Y ◁ₐ ((c F).mul P Q).hom =
    ((tAssoc X (c F P) (c F Q)).hom ≫ₐ X ◁ₐ ((c F).mul P Q).hom) ≫ₐ _
  erw [raₐ% tAssoc_nat, tMap_aid, Mor.seq_assoc, wl_seq_wr, wr_seq_wl]

theorem drop_nat {X Y} (f : Mor X Y) :
    f ▷ₐ c F (tUnit W) ≫ₐ (F.dropWire Y).hom = (F.dropWire X).hom ≫ₐ f := by
  change _ ≫ₐ Y ◁ₐ (c F).unit.inv ≫ₐ (tRUnit Y).hom =
    (X ◁ₐ (c F).unit.inv ≫ₐ (tRUnit X).hom) ≫ₐ _
  erw [Mor.seq_assoc, ← tRUnit_nat, raₐ% wl_seq_wr, raₐ% wr_seq_wl]

def triple (X P Q) : IsoA ((c F X ⊗ₒ c F P) ⊗ₒ c F Q) (c F ((X ⊗ₒ P) ⊗ₒ Q)) :=
  (((c F).mul X P).tensor (.refl _)).trans ((c F).mul ..)

theorem gather_triple (X P Q) :
    (F.gather (c F X) P Q).hom ≫ₐ ((c F).mul ..).hom =
      (triple F X P Q).hom ≫ₐ (c F).map (tAssoc X P Q).hom := by
  change ((tAssoc _ (c F P) (c F Q)).hom ≫ₐ c F X ◁ₐ ((c F).mul P Q).hom) ≫ₐ _ =
    (((c F).mul X P).hom ▷ₐ c F Q ≫ₐ ((c F).mul ..).hom) ≫ₐ _
  erw [Mor.seq_assoc, Mor.seq_assoc]
  exact ((c F).assoc ..).symm

theorem drop_mul (X) :
    (F.dropWire (c F X)).hom ≫ₐ (IsoA.refl _).hom =
      ((c F).mul X (tUnit W)).hom ≫ₐ (c F).map (tRUnit X).hom := by
  change (c F X ◁ₐ (c F).unit.inv ≫ₐ (tRUnit _).hom) ≫ₐ aid _ = _

  erw [Mor.seq_aid, ← (c F).runit, ← raₐ% wl_seq, IsoA.inv_hom, tMap_aid, Mor.aid_seq]

theorem mul_nat (X) {P Q} (g : Mor P Q) :
    c F X ◁ₐ (c F).map g ≫ₐ ((c F).mul X Q).hom =
      ((c F).mul X P).hom ≫ₐ (c F).map (X ◁ₐ g) := by
  erw [← (c F).map_aid X, (c F).mul_nat]

end

structure BaseIso (F : TFun W R.B) (G : TFun W S.B) (m : AddMap R S) (D : S.C) where
  app (X) : Mor (m.c (c F X)) (c G X ⊗ₒ D)
  iso (X) : (app X).IsIso
  nat {X Y} (g : Mor X Y) :
    m.c.map ((c F).map g) ≫ₐ app Y = app X ≫ₐ (c G).map g ▷ₐ D

variable (j : BaseIso F G m D)

def BaseIso.word {X : W} {Y : R.C} {Z : S.C}
    (i : IsoA Y (c F X)) (k : IsoA Z (c G X)) : Mor (m.c Y) (Z ⊗ₒ D) :=
  m.c.map i.hom ≫ₐ j.app X ≫ₐ k.inv ▷ₐ D

theorem BaseIso.word_refl (X) :
    j.word (X := X) (.refl _) (.refl _) = j.app X := by
  simp [word, IsoA.refl]

theorem BaseIso.word_nat {X X' : W} {Y Y' : R.C} {Z Z' : S.C}
    {i : IsoA Y (c F X)} {k : IsoA Z (c G X)}
    {i' : IsoA Y' (c F X')} {k' : IsoA Z' (c G X')}
    {f : Mor Y Y'} {g : Mor Z Z'} {u : Mor X X'}
    (h : f ≫ₐ i'.hom = i.hom ≫ₐ (c F).map u)
    (h' : g ≫ₐ k'.hom = k.hom ≫ₐ (c G).map u) :
    m.c.map f ≫ₐ j.word i' k' = j.word i k ≫ₐ g ▷ₐ D := by
  have e : (c G).map u ≫ₐ k'.inv = k.inv ≫ₐ g := by
    apply k.hom_isIso.cancel_left.mp
    rw [← raₐ% h', k'.hom_inv, Mor.seq_aid, raₐ% k.hom_inv]
  simp only [word, Mor.seq_assoc]
  rw [← raₐ% m.c.map_seq, h, raₐ% m.c.map_seq, raₐ% j.nat, ← wr_seq, e, wr_seq]

def BaseIso.pair (X P : W) :
    Mor (m.c (c F X ⊗ₒ c F P)) ((c G X ⊗ₒ c G P) ⊗ₒ D) :=
  j.word ((c F).mul X P) ((c G).mul X P)

structure Starts (v : m.Mover F G) : Prop where
  iso (Y P) : (v.app Y P).IsIso
  nat {Y Y'} (f : Mor Y Y') (P) :
    m.c.map (f ▷ₐ c F P) ≫ₐ v.app Y' P = v.app Y P ≫ₐ m.c.map f ▷ₐ c G P

  base (X P) :
    v.app (c F X) P ≫ₐ j.app X ▷ₐ c G P =
      j.pair X P ≫ₐ (tSwapRight (c G X) (c G P) D).hom

-- Some naturality specializations.
theorem swap_left {C : Ac} [Tensor C] {X Y : C} (f : Mor X Y) (Z D : C) :
    (tSwapRight X Z D).hom ≫ₐ (f ▷ₐ D) ▷ₐ Z =
      (f ▷ₐ Z) ▷ₐ D ≫ₐ (tSwapRight Y Z D).hom := (tSwapRight_nat ..).symm

theorem swap_mid {C : Ac} [Tensor C] {Y Z : C} (g : Mor Y Z) (X D : C) :
    (X ◁ₐ g) ▷ₐ D ≫ₐ (tSwapRight X Z D).hom =
      (tSwapRight X Y D).hom ≫ₐ (X ⊗ₒ D) ◁ₐ g := by
  rw [tSwapRight_nat, tMap_aid]

theorem cancel_wr {C : Ac} [Tensor C] {X Y : C} {f : Mor X Y}
    (h : f.IsIso) (Z : C) : (f ▷ₐ Z).IsIso :=
  (tRight Z).map_isIso h

namespace Starts

variable {j : BaseIso F G m D} {v : m.Mover F G} (h : Starts j v)
include h

theorem step (X P Q : W) :
    v.app (c F X ⊗ₒ c F P) Q ≫ₐ j.pair X P ▷ₐ c G Q =
      j.word (triple F X P Q) (triple G X P Q) ≫ₐ
        (tSwapRight (c G X ⊗ₒ c G P) (c G Q) D).hom := by
  let u := (c F).mul X P
  let w := (c G).mul X P
  have e : j.word (triple F X P Q) (triple G X P Q) =
      m.c.map (u.hom ▷ₐ c F Q) ≫ₐ
        j.pair (X ⊗ₒ P) Q ≫ₐ (w.inv ▷ₐ c G Q) ▷ₐ D := by
    simp only [triple, BaseIso.pair, BaseIso.word, IsoA.trans, IsoA.tensor, IsoA.refl,
      m.c.map_seq, wr_seq, Mor.seq_assoc]
    rfl
  change _ ≫ₐ (m.c.map u.hom ≫ₐ j.app _ ≫ₐ w.inv ▷ₐ D) ▷ₐ c G Q = _
  erw [wr_seq, ← raₐ% h.nat, wr_seq, raₐ% h.base, swap_left,
    e]
  simp only [Mor.seq_assoc]

theorem assoc_wire (X P Q : W) :
    m.c.map (F.gather (c F X) P Q).hom ≫ₐ v.app (c F X) (P ⊗ₒ Q) =
      v.app (c F X ⊗ₒ c F P) Q ≫ₐ v.app (c F X) P ▷ₐ c G Q ≫ₐ
        (G.gather (m.c (c F X)) P Q).hom := by
  have e : m.c.map (F.gather (c F X) P Q).hom ≫ₐ j.pair X (P ⊗ₒ Q) =
      j.word (triple F X P Q) (triple G X P Q) ≫ₐ
        (G.gather (c G X) P Q).hom ▷ₐ D :=
    j.word_nat (gather_triple F ..) (gather_triple G ..)
  apply (cancel_wr (j.iso X) (c G (P ⊗ₒ Q))).cancel_right.mp
  simp only [Mor.seq_assoc]
  erw [h.base, raₐ% e, G.gather_swap]
  symm
  erw [← gather_nat, ← raₐ% wr_seq, h.base, raₐ% wr_seq, raₐ% h.step]
  rfl

theorem unit_wire (X : W) :
    m.c.map (F.dropWire (c F X)).hom =
      v.app (c F X) (tUnit W) ≫ₐ (G.dropWire (m.c (c F X))).hom := by
  have e : m.c.map (F.dropWire (c F X)).hom ≫ₐ j.app X =
      j.pair X (tUnit W) ≫ₐ (G.dropWire (c G X)).hom ▷ₐ D := by
    rw [← j.word_refl]
    exact j.word_nat (drop_mul F ..) (drop_mul G ..)
  apply (j.iso X).cancel_right.mp
  erw [Mor.seq_assoc, e, G.dropWire_swap, ← drop_nat, raₐ% h.base]
  rfl

theorem spectator_wire (X : W) {P Q} (g : Mor P Q) :
    m.c.map (c F X ◁ₐ (c F).map g) ≫ₐ v.app (c F X) Q =
      v.app (c F X) P ≫ₐ m.c (c F X) ◁ₐ (c G).map g := by
  have e : m.c.map (c F X ◁ₐ (c F).map g) ≫ₐ j.pair X Q =
      j.pair X P ≫ₐ (c G X ◁ₐ (c G).map g) ▷ₐ D :=
    j.word_nat (mul_nat F ..) (mul_nat G ..)
  apply (cancel_wr (j.iso X) (c G Q)).cancel_right.mp
  simp only [Mor.seq_assoc]
  erw [h.base, raₐ% e, swap_mid, wl_seq_wr, ← wr_seq_wl (j.app X), raₐ% h.base]

theorem map_wire {n : AddMap R S} {E : S.C} {k : BaseIso F G n E}
    {u : n.Mover F G} (h' : Starts k u) (α : AT m.c n.c) (f : Mor D E)
    (sq : ∀ X, α.app (c F X) ≫ₐ k.app X = j.app X ≫ₐ c G X ◁ₐ f)
    (X P : W) :
    α.app _ ≫ₐ u.app (c F X) P =
      v.app (c F X) P ≫ₐ α.app (c F X) ▷ₐ c G P := by
  have step : α.app _ ≫ₐ k.pair X P =
      j.pair X P ≫ₐ (c G X ⊗ₒ c G P) ◁ₐ f := by
    simp only [BaseIso.pair, BaseIso.word, Mor.seq_assoc]
    erw [← raₐ% α.natural, raₐ% sq, wl_seq_wr, wr_seq_wl]
  have sw := tSwapRight_nat (aid (c G X)) (aid (c G P)) f
  rw [tMap_aid] at sw
  apply (cancel_wr (k.iso X) (c G P)).cancel_right.mp
  simp only [Mor.seq_assoc]
  erw [← wr_seq, sq, wr_seq, raₐ% h.base, h'.base, raₐ% step, sw]
  rfl

end Starts
end OAI.NumberTheory.Langlands.FundamentalCurve.MoverTest
