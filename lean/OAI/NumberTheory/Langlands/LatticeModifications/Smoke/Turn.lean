module
public import OAI.NumberTheory.Langlands.LatticeModifications.Smoke.Tile
public import OAI.NumberTheory.Langlands.StorageLiberate

/-! Whiskering with a charged battery and rewiring -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Smoke

open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {V A C : Ac.{0}} [Tensor A] {F : AF A C} {Γ : AF V C}
variable {S : ActionA V A} {T : ActionA C A}
variable (m : S.ModData T Γ) (z : (ActionA.regular A).ModData T F)
variable {X Y : V} {x y a b : A}

variable {d : A}

def start (x : A) : IsoA x (tUnit _ ⊗ₒ x) :=
  (tRUnit x).symm.trans (tBraid (tUnit A) x).symm

def turn (i : IsoA (S X (tUnit _)) (S X d)) (w : IsoA (x ⊗ₒ d) a) :
    IsoA (S X x) (S X a) :=
  ((S.left X).iso (start x)).trans ((shear i x).trans
    (((S.left X).iso (tBraid d x)).trans ((S.left X).iso w)))

private lemma turn_hom (i : IsoA (S X (tUnit _)) (S X d)) (w : IsoA (x ⊗ₒ d) a) :
    (turn i w).hom =
      S.map (aid X) (start x).hom ≫ₐ (shear i x).hom ≫ₐ
        S.map (aid X) (tBraid d x).hom ≫ₐ S.map (aid X) w.hom := rfl

lemma Tile.turns {m' : S.ModData T Γ} {z' : (ActionA.regular A).ModData T F}
    {i : IsoA (S X (tUnit _)) (S X d)} {u : IsoA (F (tUnit _)) (F d)} {r : Mor (Γ X) (F y)}
    (h : Tile m' z' r i.hom u.hom) (w : IsoA (x ⊗ₒ d) a) :
    Tile m' z' r (turn i w).hom ((z'.active.addIso u x).hom ≫ₐ F.map w.hom) := by
  have e := (tile m' z' r (start x).hom).seq ((h.whisker x).seq
    ((tile _ _ _ (tBraid d x).hom).seq (tile _ _ _ w.hom)))
  rw [raₐ% z'.active.wr_braid,← raₐ% F.map_seq] at e
  have : (start x).hom ≫ₐ (tBraid (tUnit A) x).hom = (tRUnit x).inv := by simp [start]
  rw [this,← Mor.seq_assoc (F.map _)] at e
  exact e

private lemma start_natural (g : Mor x y) :
    g ≫ₐ (start y).hom = (start x).hom ≫ₐ (tUnit A ◁ₐ g) := by
  simp only [start,IsoA.trans_hom,IsoA.symm_hom]
  apply (tBraid (tUnit A) y).hom_isIso.cancel_right.mp
  simp only [Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid]
  rw [tBraid_nat,IsoA.inv_hom_seq]
  apply (tRUnit y).hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc,Mor.seq_assoc,tRUnit_nat,IsoA.inv_hom_seq,IsoA.inv_hom,Mor.seq_aid]

private lemma cross {f : Mor X Y} {g : Mor x y} {q : Mor a b} {u : Mor x a} {v : Mor y b}
    (w : g ≫ₐ v = u ≫ₐ q) :
    S.map f g ≫ₐ S.map (aid _) v = S.map (aid _) u ≫ₐ S.map f q := by
  rw [← S.map_seq,← S.map_seq,Mor.seq_aid,Mor.aid_seq,w]

lemma turn_natural {i : IsoA (S X (tUnit _)) (S X d)} {j : IsoA (S Y (tUnit _)) (S Y d)}
    {f : Mor X Y}
    (h : S.map f (aid _) ≫ₐ j.hom = i.hom ≫ₐ S.map f (aid _))
    {w : IsoA (x ⊗ₒ d) a} {v : IsoA (y ⊗ₒ d) b} {g : Mor x y} {q : Mor a b}
    (hg : (g ▷ₐ d) ≫ₐ v.hom = w.hom ≫ₐ q) :
    S.map f g ≫ₐ (turn j v).hom = (turn i w).hom ≫ₐ S.map f q := by
  rw [turn_hom,turn_hom,raₐ% cross (start_natural g),raₐ% shear_natural h,
    raₐ% cross (tBraid_nat ..),cross hg]
  simp only [Mor.seq_assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Smoke
