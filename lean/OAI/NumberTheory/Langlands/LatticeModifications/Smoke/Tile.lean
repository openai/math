module
public import OAI.NumberTheory.Langlands.ActionA.ModData.Zipped
public import OAI.NumberTheory.Langlands.Active.ActiveMore

/-! Meter calculus on spectator rows -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Smoke

open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {V A C : Ac.{0}} [Tensor A] {F : AF A C} {Γ : AF V C}
variable {S : ActionA V A} {T : ActionA C A}
variable (m : S.ModData T Γ) (z : (ActionA.regular A).ModData T F)
variable {X Y : V} {x y a b : A}

def row (r : Mor (Γ X) (F x)) (a) : Mor (Γ (S X a)) (F (x ⊗ₒ a)) :=
  (m.move _ _).inv ≫ₐ T.map r (aid a) ≫ₐ (z.zip _ _).hom

lemma through (r : Mor (Γ X) (F x)) (a) :
    (m.move X a).hom ≫ₐ row m z r a =
      T.map r (aid a) ≫ₐ (z.zip _ _).hom :=
  IsoA.hom_inv_seq ..

lemma row_passive (r : Mor (Γ X) (F x)) (f : Mor a b) :
    Γ.map (S.map (aid X) f) ≫ₐ row m z r b =
      row m z r a ≫ₐ F.map (x ◁ₐ f) := by
  apply (m.move X a).hom_isIso.cancel_left.mp
  rw [← raₐ% m.natural, through, raₐ% through, z.zip_left,
    ← raₐ% T.map_seq,← raₐ% T.map_seq]
  simp

lemma row_extend {r : Mor (Γ X) (F x)} {s : Mor (Γ Y) (F y)}
    {f : Mor X Y} {g : Mor (F x) (F y)} (h : Γ.map f ≫ₐ s = r ≫ₐ g) (a) :
    Γ.map (S.map f (aid a)) ≫ₐ row m z s a = row m z r a ≫ₐ z.active.wr g a := by
  apply (m.move X a).hom_isIso.cancel_left.mp
  rw [← raₐ% m.natural, through, raₐ% through,z.zip_right,
    ← raₐ% T.map_seq,← raₐ% T.map_seq,h]

lemma row_assoc (r : Mor (Γ X) (F x)) (a b) :
    Γ.map (S.assoc X a b).hom ≫ₐ row m z r (a ⊗ₒ b) =
      row m z (row m z r a) b ≫ₐ F.map (tAssoc x a b).hom := by
  apply (m.move (S X a) b).hom_isIso.cancel_left.mp
  have e : (T.map (m.move X a).hom (aid b)).IsIso :=
    (T.iso (m.move _ _) (IsoA.refl _)).hom_isIso
  apply e.cancel_left.mp
  rw [raₐ% m.assoc,through,raₐ% through,← raₐ% T.map_seq,through,
    raₐ% T.map_seq,z.zip_assoc,raₐ% T.assoc_nat]
  simp

def shear (i : IsoA (S X a) (S X b)) (d) :
    IsoA (S X (a ⊗ₒ d)) (S X (b ⊗ₒ d)) :=
  (S.assoc ..).symm.trans ((S.iso i (IsoA.refl d)).trans (S.assoc ..))

variable (r : Mor (Γ X) (F x)) {c : A}

def Tile (f : Mor (S X a) (S X b)) (g : Mor (F a) (F b)) : Prop :=
  Γ.map f ≫ₐ row m z r b = row m z r a ≫ₐ z.active.wl x g

lemma tile (f : Mor a b) : Tile m z r (S.map (aid X) f) (F.map f) := by
  rw [Tile,z.active.wl_passive,row_passive]

variable {m z r}

lemma Tile.seq {f g h k} (i : Tile m z r (a := a) (b := b) f g)
    (j : Tile m z r (b := c) h k) : Tile m z r (f ≫ₐ h) (g ≫ₐ k) := by
  unfold Tile at *
  rw [Γ.map_seq,Mor.seq_assoc,j,← Mor.seq_assoc,i,Mor.seq_assoc,z.active.wl_seq]

lemma Tile.whisker {i : IsoA (S X a) (S X b)} {g} (w : Tile m z r i.hom g) (d) :
    Tile m z r (shear i d).hom (z.active.wr g d) := by
  have h : (S.assoc X a d).hom ≫ₐ (shear i d).hom =
      S.map i.hom (aid d) ≫ₐ (S.assoc ..).hom := IsoA.hom_inv_seq ..
  unfold Tile
  have e : (Γ.map (S.assoc X a d).hom).IsIso := (Γ.iso _).hom_isIso
  apply e.cancel_left.mp
  rw [← raₐ% Γ.map_seq,h,raₐ% Γ.map_seq,row_assoc,raₐ% row_assoc,
    raₐ% row_extend m z w,z.active.w_assoc]

lemma shear_natural {i : IsoA (S X a) (S X b)} {j : IsoA (S Y a) (S Y b)}
    {f : Mor X Y} (w : S.map f (aid a) ≫ₐ j.hom = i.hom ≫ₐ S.map f (aid b)) (g : Mor x y) :
    S.map f (a ◁ₐ g) ≫ₐ (shear j y).hom =
      (shear i x).hom ≫ₐ S.map f (b ◁ₐ g) := by
  apply (S.assoc X a x).hom_isIso.cancel_left.mp
  rw [← raₐ% S.assoc_nat]
  change _ ≫ₐ _ ≫ₐ (S.assoc ..).inv ≫ₐ S.map j.hom (aid y) ≫ₐ _ =
    _ ≫ₐ ((S.assoc ..).inv ≫ₐ S.map i.hom (aid x) ≫ₐ _) ≫ₐ _
  rw [IsoA.hom_inv_seq,Mor.seq_assoc,Mor.seq_assoc,IsoA.hom_inv_seq,
    ← S.assoc_nat,← raₐ% S.map_seq,← raₐ% S.map_seq,w,Mor.aid_seq,Mor.seq_aid]

end OAI.NumberTheory.Langlands.LatticeModifications.Smoke
