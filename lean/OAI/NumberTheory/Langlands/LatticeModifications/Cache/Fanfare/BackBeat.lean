module

public import OAI.NumberTheory.Langlands.DG.Control
public import OAI.NumberTheory.Langlands.DG.FullDom
public import OAI.NumberTheory.Langlands.DG.SeqClient

/-! # Conjugacy from generator samples -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open CategoryTheory

open DG

noncomputable section

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {R X Y Z : DGCat.{0}}
variable {A : Type} [SmallCategory A]
variable {r : A ⥤ R.Obj} {j : Enh R X}
  {P : Diag seq R → Prop}

/-- Sample of a conjugacy on an ordinary diagram. -/
def Sample (i : A ⥤ X.Obj) {F G : Enh X Y} (f : F ⟶ F) (g : G ⟶ G) : Prop :=
  (∀ a b, Y.NoNeg (F.ob (i.obj a)) (G.ob (i.obj b))) ∧
  ∃ k : ∀ a, F.ob (i.obj a) ≅ G.ob (i.obj a),
    (∀ a, atV f (i.obj a) ≫ (k a).hom = (k a).hom ≫ atV g (i.obj a)) ∧
    (∀ {a b} (u : a ⟶ b),
      F.h.map (i.map u) ≫ (k b).hom = (k a).hom ≫ G.h.map (i.map u))

/-- Lift samples via control on the raw category, then FF via ScriptUP. -/
lemma backBeat {F G : Enh X Y} {f : F ⟶ F} {g : G ⟶ G}
    (c : Control R Y r) (up : seq.ScriptUP P j Y)
    (uF : seq.Realizes P j F) (uG : seq.Realizes P j G)
    (h : Sample (r ⋙ j.h) f g) :
    ∃ e : F ≅ G, f ≫ e.hom = e.hom ≫ g := by
  obtain ⟨n, k, a, b⟩ := h
  let d : r ⋙ (F.comp j).h ≅ r ⋙ (G.comp j).h :=
    NatIso.ofComponents k (fun u => by
      dsimp only [Functor.comp_map]
      rw [DGCat.Obj.comp_h_map, DGCat.Obj.comp_h_map]
      exact b u)
  obtain ⟨i, ti⟩ := c.lift_iso (F := F.comp j) (G := G.comp j) n d
  obtain ⟨e, te⟩ := up.lift_iso uF uG i
  refine ⟨e, (up.bijective F G uF uG).injective ?_⟩
  rw [(j.pre Y).h.map_comp, (j.pre Y).h.map_comp, te]
  apply c.ext (F := F.comp j) (G := G.comp j) n
  intro v
  simp only [atV_comp, ti, atV_pre]
  exact a v

section slots

variable {B : Type} [SmallCategory B]
  (i : A ⥤ X.Obj) (l : B ⥤ Z.Obj)
  (hot : A → B → Prop)

def ByRows : Prop :=
  ∀ a a', Control Z Y (FullDom.inc (fun b => hot a b ∧ hot a' b) ⋙ l)

variable {F G : Enh X (Z ⇉ Y)} (f : F ⟶ F) (g : G ⟶ G)

local notation "x" a:max => i.obj a
local notation "z" b:max => l.obj b
local notation "P" a:max => F.ob (x a)
local notation "Q" a:max => G.ob (x a)

lemma byRows (c : ByRows (Y := Y) l hot)
    (n : ∀ a a' b b', hot a b → hot a' b' →
      Y.NoNeg ((P a).ob (z b)) ((Q a').ob (z b')))
    (k : ∀ a b, hot a b → ((P a).ob (z b) ≅ (Q a).ob (z b)))
    (step : ∀ a b h, atV (atV f (x a)) (z b) ≫ (k a b h).hom =
      (k a b h).hom ≫ atV (atV g (x a)) (z b))
    (hnat : ∀ a b b' h h' (u : b ⟶ b'),
      (P a).h.map (l.map u) ≫ (k a b' h').hom =
      (k a b h).hom ≫ (Q a).h.map (l.map u))
    (vnat : ∀ a a' b h h' (u : a ⟶ a'),
      atV (F.h.map (i.map u)) (z b) ≫ (k a' b h').hom =
      (k a b h).hom ≫ atV (G.h.map (i.map u)) (z b)) :
    Sample i f g := by
  let d a a' := FullDom.inc (fun b => hot a b ∧ hot a' b) ⋙ l
  have neg a a' b b' :
      Y.NoNeg ((P a).ob ((d a a').obj b)) ((Q a').ob ((d a a').obj b')) :=
    n a a' _ _ b.ok.1 b'.ok.2
  have lift (a) : ∃ e : P a ≅ Q a, ∀ b h, atV e.hom (z b) = (k a b h).hom := by
    let v : d a a ⋙ (P a).h ≅ d a a ⋙ (Q a).h :=
      NatIso.ofComponents (fun b => k a b.val b.ok.1)
        (fun {b b'} => hnat a b.val b'.val b.ok.1 b'.ok.1)
    obtain ⟨e, p⟩ := (c a a).lift_iso (F := P a) (G := Q a) (neg a a) v
    exact ⟨e, fun b h => p ⟨b, h, h⟩⟩
  choose e ev using lift
  refine ⟨fun a a' => (c a a').noNeg (neg a a'), e, fun a => ?_, fun {a a'} u => ?_⟩
  · refine (c a a).ext (neg a a) (fun b => ?_)
    rw [atV_comp, atV_comp]
    erw [ev a b.val b.ok.1]
    exact step a b.val b.ok.1
  · refine (c a a').ext (neg a a') (fun b => ?_)
    rw [atV_comp, atV_comp]
    erw [ev a b.val b.ok.1, ev a' b.val b.ok.2]
    exact vnat a a' b.val b.ok.1 b.ok.2 u

end slots

end

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
