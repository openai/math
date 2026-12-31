module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal.LaunchRep

/-!
# Transfer frames on the common domain along fractions
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open CategoryTheory DG Filter


namespace Signal

variable {G H : Graph} {C T : Type*} [Category* C] [Category* T]
variable {S : Signal G H}
variable {X : Roll G T C} {Y : Roll H T C}
variable {U : G.Rep (T ⥤ C)} {V : H.Rep (T ⥤ C)}

namespace Yoke

variable (y : S.Yoke X Y) (h : S.Full) (c : S.Carry U V) (a : Y.Frame V)

def legIso (i t) (k : S.Both X Y i t) : (U.obj i).obj t ≅ X.obj i t :=
  (c.iso i).app t ≪≫ (a.vertex _).iso _ k.2 ≪≫ (y.iso _ _ k.1 k.2).symm

@[reassoc] private theorem legIso_y (i t) (k : S.Both X Y i t) :
    (y.legIso c a i t k).hom ≫ (y.iso _ _ k.1 k.2).hom =
    (c.iso i).hom.app t ≫ ((a.vertex _).iso _ k.2).hom := by
  simp [legIso]

theorem test (i) {t u} (f : t ⟶ u) (k l) :
    (U.obj i).map f ≫ (y.legIso c a i u l).hom =
      (y.legIso c a i t k).hom ≫ X.map i f := by
  rw [← cancel_mono (y.iso _ _ l.1 l.2).hom, Category.assoc, legIso_y,
    (c.iso i).hom.naturality_assoc, (a.vertex _).naturality f k.2,
    Category.assoc, y.natural i f k.1 k.2, legIso_y_assoc]

@[reassoc] private theorem pin_frame {i j} (e : G.edge i j) (p : S.paths e) (t k) :
    (S.peg V e p).app t ≫ ((a.vertex _).iso _ k).hom =
    ((a.vertex _).iso _ k).hom ≫ S.pin Y e p t := by
  unfold peg pin
  cases S.den e p with
  | none => simp
  | some d => exact a.naturality d t k k

include h in
theorem edge {i j} (e : G.edge i j) (t k l) :
    (U.map e).app t ≫ (y.legIso c a j t l).hom =
      (y.legIso c a i t k).hom ≫ X.stroke e t := by
  let p := (h e).some
  have := c.isIso e p
  rw [← cancel_mono (y.iso _ _ l.1 l.2).hom, Category.assoc, legIso_y,
    ← cancel_epi ((c.iso i).inv.app t), ← cancel_epi ((S.peg V e p).app t),
    ← Category.assoc ((U.map e).app t), ← Category.assoc ((c.iso i).inv.app t),
    ← Category.assoc, ← NatTrans.comp_app, ← NatTrans.comp_app, ← NatTrans.comp_app,
    c.commute, a.naturality _ t k.2]
  simp only [legIso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Category.assoc,
    Iso.inv_hom_id_app_assoc, pin_frame_assoc, y.commute]

def shift (y : S.Yoke X Y) (h : S.Full) (c : S.Carry U V) (a : Y.Frame V) :
    (S.overlap X Y).Frame U where
  vertex i := ⟨y.legIso c a i, y.test c a i⟩
  naturality := y.edge h c a

end Yoke
end Signal
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
